import Lib.Birational.BaseChange
import Lib.Birational.Canonical
import Lib.Cartier.Period.Bounded
import Lib.Pluricanonical.Logarithmic

/-!
# The Cartier operator at a prime divisor

This file shows that the Cartier operator does not raise the poles of top forms, in a way that can
be seen from characteristic zero. Let `L / k` be a function field of characteristic zero with a
transcendence basis `z`, reduced modulo almost all primes `p` (`Reduction`).

At a prime divisor `O` let `g ≠ 0` multiply the coefficients `f` of the regular forms `f dz` into
`O`. So the forms `f dz` with `g f ∈ O` are those with poles at most `D`, for some `D ≥ 0`.
The operator
keeps them, and it divides by `p` the degree of `g f` in a suitable space of regular functions
(`Reduction.exists_mul_cartierOperator_mem_pow`, used in
`Lib.Birational.Effective.AdjointDivisor`). In the ultraproduct of the reductions it follows that
after multiplication by suitable polynomials in coordinates `t` of a subfield the operator removes
poles of bounded order at each `O` that does not contain the subfield, up to a fixed multiple of the
pole of `t` (`Reduction.eventually_smul_cartier_mem_constantSpan`, used in `Lib.Cartier.Generation`,
`Lib.Cartier.WeakPositivity` and `Lib.Cartier.Period.Descent`). As the operator takes `β^p` out as
`β`, it divides poles by `p` (`Reduction.neg_ord_le_of_mem_image_cartierOperator`, used in
`New.Curves.SharpMordell.MilnorWood.Halving`).

Reference: Schwede, A canonical linear system associated to adjoint divisors in characteristic
p > 0, 2014, introduction.
-/

open Filter FunctionField Set Submodule Ultrafilter.Ultraproduct

namespace Cartier.Reduction

variable {k K L σ : Type} [Field k] [CharZero k] [Field K] [Field L] [Algebra k K] [Algebra k L]
  [Fintype σ] [DecidableEq σ] (R : Reduction k L)

section Subfield

variable {z : σ → K} {O : ValuationSubring K} (hz : IsTranscendenceBasis k z)
  (hO : IsDivisorial k O) {g : K} (cancels : ∀ a ∈ formsAt k ∅ O z 1, g * a ∈ O)
include hz hO cancels

/-- **The Cartier operator does not raise poles, and divides degrees by `p`.** Let `ι` embed a field
`K` with coordinates `z` in `L`, and let `f dz ↦ C f dz` be the operator modulo `p`. Let `O` be a
prime divisor of `K`, let `g ∈ K` multiply the coefficient `a` of each regular form `a dz` into `O`,
and let `Q ⊆ O` be finite. Then there are spaces `H p` of regular functions modulo `p`: polynomials
of bounded degree in their members have a class in the span of `O` over the constants. For almost
all `p` they contain `1` and the reduction of `Q` and have this property: if `g f` is a polynomial
of degree at most `n p` in members of `H p`, then `g C f` is one of degree at most `n + 2`. -/
theorem exists_mul_cartierOperator_mem_pow (ι : K →ₐ[k] L) {Q : Set K} (finite : Q.Finite)
    (subset : Q ⊆ O) :
    ∃ H : ∀ p, Submodule (R.κ p) (R.Λ p),
      (∀ (n : ℕ) y, (∀ᶠ p in primeUltrafilter, y p ∈ H p ^ n) →
        primeUltrafilter.classOf y ∈ R.constantSpan (ι '' O)) ∧
      ∀ᶠ p : Nat.Primes in primeUltrafilter, affineForms (R.κ p) (R.red p '' (ι '' Q)) ≤ H p ∧
        ∀ (n : ℕ) f, R.red p (ι g) * f ∈ H p ^ (n * p) →
          R.red p (ι g) * cartierOperator p (R.red p ∘ ι ∘ z) f ∈ H p ^ (n + 2) := by
  -- Take local coordinates `v`, with `dv = J dz`. This form is regular, so `g J ∈ O`.
  have := R.fg.of_algHom ι
  let B := hO.isOver.toSubalgebra
  obtain ⟨v, -, hv : IsLocalCoordinates B v, -⟩ :=
    hO.exists_isLocalCoordinates hz.trdeg_eq_fintypeCard
  let J := jacobian (partials k z) v
  have regular : g * J ∈ O :=
    cancels J (by simpa using mul_jacobian_pow_mem_formsAt (m := 1) hz O.one_mem hv.mem)
  -- Choose `H ∋ g J` so that modulo `p` each member of `H^(n p)` is a sum `∑ a_α^p v^α` with
  -- `a_α ∈ H^(n + 1)`.
  have : IsLocalRing B := inferInstanceAs (IsLocalRing O)
  have := hv.essFiniteType
  have image : range (ι.comp B.val) = ι '' O := (image_eq_range ι O).symm
  obtain ⟨H, H', reduces, expansion : ∀ᶠ p : Nat.Primes in primeUltrafilter,
      affineForms (R.κ p) (R.red p '' (ι '' insert (g * J) Q)) ≤ H' p ∧
        ∀ n : ℕ, H' p ^ (n * p) ≤ pthExpansions p (H' p ^ (n + 1)) (R.red p ∘ ι ∘ v)⟩ :=
    R.hom.exists_reduces_pow_le_pthExpansions (ι.comp B.val) hv.span_eq_top
      ((finite.insert (g * J)).image ι) (image ▸ image_mono (insert_subset regular subset))
  -- The powers of `H'` are reductions of spaces of regular functions.
  refine ⟨H', fun n _ ↦ image ▸ classOf_mem_constantSpan (reduces.pow n), ?_⟩
  -- Modulo `p` the operators `C z` and `C v` differ by the factor `J`.
  let r (p a) := R.red p (ι a)
  let C (w : σ → K) (p : Nat.Primes) := cartierOperator p (r p ∘ w)
  have hr : IsAlmostAlgHom R.constHom r := R.hom.comp_algHom ι
  have change : ∀ᶠ p : Nat.Primes in primeUltrafilter,
      ∀ y ∈ pthField p (r p ∘ v), C z p (r p J * y) = r p J * C v p y :=
    R.cartierOperator_jacobian_mul ι hv.basis hz
  filter_upwards [expansion, change, R.isPIndependent (hv.basis.1.map' ι.injective),
    hr.map_mul g J, hr.map_ne_zero ((hz.jacobian_ne_zero_iff _).2 hv.basis)]
    with p ⟨holds, expands⟩ change independent mul J_ne
  refine ⟨.trans (span_mono (by grind)) holds, fun n f hf ↦ ?_⟩
  -- Let `f = J y` and `u = g J`. Then `u^p y = u^(p-1) g f` is such a sum.
  obtain ⟨y, rfl : r p J * y = f⟩ := mul_left_surjective₀ J_ne f
  set u := r p (g * J)
  have power : u ^ (p - 1 : ℕ) ∈ H' p ^ (p : ℕ) :=
    pow_le_pow_right' (one_le.2 (holds one_mem_affineForms)) (Nat.sub_le ..)
      (pow_mem_pow _ (holds (mem_affineForms (by grind))) _)
  have split : u ^ (p : ℕ) * y = r p g * (r p J * y) * u ^ (p - 1 : ℕ) := by
    rw [← pow_sub_one_mul p.2.ne_zero u, mul]
    ring
  have sum : u ^ (p : ℕ) * y ∈ pthExpansions p (H' p ^ (n + 2)) (r p ∘ v) := by
    refine expands (n + 1) ?_
    rw [split, add_one_mul, pow_add]
    exact mul_mem_mul hf power
  -- So `g C f` is the value of the operator of `dv` on this sum, one of the coefficients `a_α`.
  have value : r p g * C z p (r p J * y) = C v p (u ^ (p : ℕ) * y) := mul_left_cancel₀ J_ne <|
    calc r p J * (r p g * C z p (r p J * y))
      _ = C z p (u ^ (p : ℕ) * (r p J * y)) := by
        rw [cartierOperator_pow_mul, mul]
        ring
      _ = r p J * C v p (u ^ (p : ℕ) * y) := by
        rw [mul_left_comm, change _ (mem_pthField_of_mem_pthExpansions sum)]
  exact mem_of_eq_of_mem value (by simpa using! independent.cartierOperator_mul_monomial_mem sum 0)

variable {R} in
/-- **The Cartier operator does not raise poles**, in the ultraproduct of the reductions. Let `z` be
a transcendence basis of a subfield `K` of `L`, with the Cartier operator `Φ`. At a prime divisor
`O` of `K` let `g a ∈ O` for each regular form `a dz`; an example is the value of `dz` on vector
fields that preserve `O`. Let `g x` be a polynomial of degree `O(p)` in members of `O`
(`internalRing`). Then `g Φ x` is a combination of members of `O` with coefficients in the
ultraproduct of the fields of constants. -/
theorem smul_cartier_mem_constantSpan [Algebra K L] [IsScalarTower k K L] {x}
    (hx : g • x ∈ R.internalRing (algebraMap K L '' O)) :
    g • R.cartier (algebraMap K L ∘ z) x ∈ R.constantSpan (algebraMap K L '' O) := by
  -- Let `x` be the class of `y` and `g x` that of polynomials `w` of degree `n p` in `Q`.
  obtain ⟨y, rfl⟩ := classOf_surjective _ x
  obtain ⟨w, eq, bound⟩ := hx
  obtain ⟨Q, subset, finite, n, degree⟩ := exists_subset_image_finite_and.1 bound
  let ι := IsScalarTower.toAlgHom k K L
  -- Measure degrees in a space `H ⊇ Q` in which the operator takes degree `n p` to `n + 2`.
  obtain ⟨H, regular, divides⟩ :=
    R.exists_mul_cartierOperator_mem_pow hz hO cancels ι finite subset
  have lowered : ∀ᶠ p : Nat.Primes in primeUltrafilter,
      R.red p (ι g) * cartierOperator p (R.red p ∘ ι ∘ z) (y p) ∈ H p ^ (n + 2) := by
    filter_upwards [divides, degree, classOf_eq_iff.1 (eq.trans (smul_classOf ..))]
      with p ⟨holds, divides⟩ degree (same : w p = R.red p (ι g) * y p)
    rw [same] at degree
    exact divides n _ (pow_le_pow_left' holds _ degree)
  exact regular _ _ lowered

omit cancels in
variable {R} in
/-- **Almost all multipliers remove poles of bounded order.** Let `Φ` be the Cartier operator of
`dz` modulo the primes `p`, and let `J = det (vⱼ zᵢ)` for vector fields `v` that preserve the prime
divisor `O`. Let `J x = a y`, where `y` is a polynomial of degree `O(p)` in members of `O`
(`internalRing`) and `a ∈ K` is a fixed function. Let `t` be a transcendence basis of a subfield `E`
of `K`, let `β` and the `β tᵢ` lie in `O`, and let `a` have no pole in case `O` contains `E`.

Then for almost all multipliers `w` in `t` (`multipliers`) the value `β^(#t + 1) J Φ (x w)` of the
form `β^(#t + 1) Φ (x w) dz` on `v` lies in the span of `O` over the ultraproduct of the fields of
constants. The bound does not depend on `a`. If `v` is a basis of the vector fields that preserve
`O`, the hypothesis says that `x dz` has at most the pole of `a`, and the conclusion that the new
form is regular at `O`. -/
theorem eventually_smul_cartier_mem_constantSpan [Algebra K L] [IsScalarTower k K L] {E ι : Type}
    [Field E] [Algebra k E] [Algebra E K] [Algebra E L] [IsScalarTower E K L] [Fintype ι]
    {t : ι → E} (ht : IsTranscendenceBasis k t)
    {v : σ → Derivation k K K} (tangent : ∀ i, IsTangentAt ∅ O (v i))
    {β a : K} (hβ : β ∈ O) (poles : ∀ l, β * algebraMap E K (t l) ∈ O)
    (ha : O.IsOver E → a ∈ O) {x y}
    (hy : y ∈ R.internalRing (algebraMap K L '' O)) (eq : jacobian v z • x = a • y) :
    ∀ᶠ w in R.multipliers t,
      (β ^ (Fintype.card ι + 1) * jacobian v z) • R.cartier (algebraMap K L ∘ z) (x * w) ∈
        R.constantSpan (algebraMap K L '' O) := by
  -- Write `a = s c` with `s ∈ k(t)` and `c ∈ O`; if `O` contains `k(t)`, it contains `E`. For
  -- almost all `w` the product `s w` has degree at most `(#t + 1) p` in `t`.
  have := R.fg.tower_bot K
  have := hO.isDiscreteValuationRing
  have := ht.isAlgebraic_field
  let φ := IsScalarTower.toAlgHom k K L
  obtain ⟨s, c, hc, rfl : s • c = a⟩ := exists_smul_eq_of_isOver_imp
    fun base : O.IsOver (IntermediateField.adjoin k (range t)) ↦ ha (base.of_isIntegral E)
  filter_upwards [eventually_exists_mem_affineForms_pow s] with w ⟨u, hu, degree⟩
  -- The function `β` removes the poles of the polynomials of degree one in `t`. So
  -- `ρ = β^((#t + 1) p)` removes those of `s w`.
  set q := Fintype.card ι
  set J := jacobian v z
  let ρ := R.frob (β ^ (q + 1))
  have linear : affineForms k (range (algebraMap E L ∘ t)) ≤
      (hO.isOver.toSubalgebra.map φ).toSubmodule.comap (.mulLeft k (φ β)) :=
    span_le.2 (insert_subset ⟨β, hβ, by simp⟩ (range_subset_iff.2 fun l ↦
      ⟨_, poles l, by simp [φ, IsScalarTower.algebraMap_apply E K L]⟩))
  have power : ρ = R.pow ((q + 1) * ·) β := by
    simp only [ρ, frob_eq_pow, pow_apply, pow_mul', map_pow, ← Pi.pow_def]
  have cleared : ρ * s • w ∈ R.internalRing (φ '' O) := by
    rw [power, ← hu]
    exact pow_mul_mem_internalRing (R.hom.reduces_affineForms (finite_range _)) linear
      (fun _ ↦ le_rfl) degree
  have factors : J • (ρ * (x * w)) = ρ * s • w * c • y := by
    simp only [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply] at eq ⊢
    linear_combination ρ * w * eq
  have regular : J • (ρ * (x * w)) ∈ R.internalRing (φ '' O) :=
    factors ▸ mul_mem cleared (smul_mem_internalRing ⟨c, hc, rfl⟩ hy)
  -- The operator does not raise poles, as `J` takes the coefficients of regular forms into `O`.
  have cancels (b) (hb : b ∈ formsAt k ∅ O z 1) : J * b ∈ O := by
    simpa [mul_comm] using hb v tangent
  simpa only [ρ, cartier_frob_mul, smul_smul, mul_comm J] using
    smul_cartier_mem_constantSpan hz hO cancels regular

end Subfield

/-- **The Cartier operator divides poles by `p`**, at a prime divisor `O`. Let the space `V` of
functions reduce modulo `p` to the spaces `V' p` (`Reduces`). For each `b ≠ 0` in `V` let `b` have a
pole of order at most `t e` at `O`, and the form `b dz` one of order at most `(t + 1) e`; the order
of `dz` itself is `canonicalOrder k z O`. If modulo almost all `p` the function `g ≠ 0` is the image
`C(f)` of some `f ∈ V' p ^ j`, `j = ⌊(p - 1) / t⌋`, then `g dz` has a pole of order at most `e`.
The two bounds are chosen so that, for `p = t j + 1`, a product `f` of `j` members of `V` gives a
form `f dz` with a pole of order at most `(j - 1) t e + (t + 1) e = p e`. -/
theorem neg_ord_le_of_mem_image_cartierOperator {t : ℕ} (ht : 0 < t) {V : Submodule k L} {V'}
    (hV : R.hom.Reduces V V') {z : σ → L} {O : ValuationSubring L} {e : ℤ}
    (hz : IsTranscendenceBasis k z) (hO : IsDivisorial k O)
    (poles : ∀ b ∈ V, b ≠ 0 → -ord O b ≤ t * e ∧ -ord O b ≤ canonicalOrder k z O + (t + 1) * e)
    {g : L} (image : ∀ᶠ p : Nat.Primes in primeUltrafilter,
      R.red p g ∈ cartierOperator p (R.red p ∘ z) '' (V' p ^ ((p - 1 : ℕ) / t) :))
    (hg : g ≠ 0) : -ord O g ≤ canonicalOrder k z O + e := by
  -- Let `π` be a uniformizer and `K` the order of `dz`. The power `π^K` cancels the poles of the
  -- coefficients of regular forms.
  have := R.fg
  have := hO.isDiscreteValuationRing
  set K := canonicalOrder k z O
  obtain ⟨π, ne, hπ⟩ := exists_ord_eq O 1
  have cancels (b) (hb : b ∈ formsAt k ∅ O z 1) : π ^ K * b ∈ O :=
    (zpow_mul_mem_iff hπ).2
      (by simpa [logCanonicalOrder] using (mem_formsAt_iff_neg_ord_le R.fg hz hO).1 hb)
  -- Let `c ≥ 0` be the order of the pole of `π^(K + e)`. Then `π^(t e - c)` cancels the poles of
  -- `V`.
  let c := max 0 (-(K + e))
  have clears (b) (hb : b ∈ V) : π ^ (t * e - c) * b ∈ O :=
    (zpow_mul_mem_iff hπ).2 fun ne ↦ by grind [poles b hb ne]
  have power {n : ℤ} (nonneg : 0 ≤ n) : π ^ n ∈ O := ord_nonneg_iff.1 (by simpa [hπ])
  -- Put `j = (p - 1) / t`. Choose `f p ∈ V' p ^ j` with the images `g`: in the ultraproduct
  -- `g = Φ x`, and `π^((t e - c) j) x` is regular.
  obtain ⟨f, hf, images⟩ := by simpa only [mem_image, skolem, eventually_and] using image
  let x := primeUltrafilter.classOf f
  have value : R.cartier z x = algebraMap L _ g := classOf_eq_iff.2 images
  have cleared : R.powPredDiv t (π ^ (t * e - c)) * x ∈ R.internalRing (O : Set L) :=
    pow_mul_mem_internalRing (N := 1) hV clears
      (fun p ↦ by grw [Nat.div_le_self, Nat.sub_le, one_mul]) hf
  -- Write `π^(c j) = π^c r`. Then `π^K π^(e p) x = π^(K + e + c) r π^((t e - c) j) x` is regular.
  obtain ⟨r, hr, split : R.powPredDiv t (π ^ c) = (π ^ c) ^ 1 • r⟩ :=
    R.exists_powPredDiv_eq_pow_smul (S := (O : Set L)) ht (power (le_max_left ..)) 1
  have factors : π ^ K • (R.frob (π ^ e) * x) =
      π ^ (K + e + c) • (r * (R.powPredDiv t (π ^ (t * e - c)) * x)) := by
    have exponent : (π ^ e) ^ t = π ^ c * π ^ (t * e - c) := by
      rw [← zpow_add₀ ne, add_sub_cancel, zpow_mul', zpow_natCast]
    rw [R.frob_eq_smul_powPredDiv_pow ht, ← map_pow, exponent, map_mul, split]
    simp [zpow_add₀ ne, mul_smul, mul_assoc]
  have regular : π ^ K • (R.frob (π ^ e) * x) ∈ R.internalRing (O : Set L) := by
    rw [factors]
    exact smul_mem_internalRing (power (by omega)) (mul_mem hr cleared)
  -- The operator does not raise poles, and it takes `π^(e p)` out as `π^e`.
  rw [← image_id (O : Set L)] at regular
  have combination : π ^ K • π ^ e • algebraMap L _ g ∈ R.constantSpan O := by
    simpa [cartier_frob_mul, value, -map_zpow₀] using
      smul_cartier_mem_constantSpan hz hO cancels regular
  -- A retraction onto `L` takes combinations of members of `O` into `O`.
  obtain ⟨ρ, one : ρ 1 = 1, keeps⟩ := R.exists_retraction
  have mem : π ^ (K + e) * g ∈ O := by
    simpa [one, Algebra.algebraMap_eq_smul_one, zpow_add₀ ne, mul_assoc] using
      keeps O hO.isOver _ combination
  exact (zpow_mul_mem_iff hπ).1 mem hg

end Cartier.Reduction
