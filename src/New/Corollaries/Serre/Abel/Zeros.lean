import New.Corollaries.Serre.Abel.Pole
import Lib.Modular.Forms.Specialization
import Lib.Modular.Hecke.Height

/-!
# Abel's theorem for the Hecke points

This file constructs the auxiliary function of the proof of Serre uniformity, a function on `X(p)`
that vanishes at points isogenous to a given one; `Intersection` counts congruences with its Taylor
coefficients. Abel's theorem says which divisors on a curve are principal; here a divisor of Hecke
points is principal on `Y(p)`, as for a Borcherds product. In level one the function is a product of
modular polynomials `Φ_m(j(P), j)`. Let `F` be a Borcherds input (`BorcherdsInput T ψ`) for a prime
`p`, a matrix `ψ ≠ 0` modulo `p` and `T ≤ √p`. To each isogeny `X`, an integer matrix with
`det X > 0`, it assigns the multiplicity `c(X) = F.c (det X) (X mod p)`: zero for `det X > m₀`, at
least `L` on the hyperplane `ψ^⊥`, `tr (X adj ψ) = 0`, for `det X ≤ T`, and at most `20000 L`
times `isogenyWeight`. Put `N = 10 ^ 6 L`; only the ratio of the orders of zeros and poles matters.
A function on `X(p)` is a family of *sheets* `f g` on `ℍ`, `g ∈ SL₂(𝔽_p)`; its *norm* is their
product, and the *cusp* `g` is `∞` on `f g`.

Main result (`exists_hasHeckeDivisor`): for `P ∈ ℍ` without CM some `f` with poles of order at most
`N` in `exp (2 π i τ)` has on the sheet `f 1` the order `∑ₖ c(k X)` at `X P`, for cyclic `X`, and no
other zeros. In `Intersection` this `P` is the conjugate `Q`, and `f` is evaluated at the point of
small image. Idea: the *formal solution* of `Abel.Series`, which vanishes on the graphs
`τ = (a P + b) / d` for `P` near `∞`, specialises to a function with at least these zeros and with
poles bounded by the number of graphs at each cusp (`cuspOrder`). So the norm has no room for other
zeros; a modular unit balances the poles (`Abel.Pole`).
-/

open UpperHalfPlane Matrix Modular Finset LaurentSeries regularFunctions
open ZMod (stdAddChar)
open scoped MatrixGroups Manifold

namespace Serre.BorcherdsInput

variable {p T : ℕ} [Fact p.Prime] {ψ : MatMod p} (F : BorcherdsInput T ψ) (g : SL(2, ZMod p))

/-- The multiplicity `c(g⁻¹ X) = F.c |det X| (g⁻¹ X mod p)` of an integer matrix `X` on the sheet
`g ∈ SL₂(𝔽_p)`; for `g = 1` it is `c(X)`. For the function `f` that is to vanish at the points
isogenous to `P`, this number is the contribution of `X` to the order of vanishing of `f g` at the
point `X P`. The factor `g⁻¹` occurs because `f g (X P) = f 1 (γ⁻¹ X P)` for `γ ∈ SL₂(ℤ)` above `g`.
The multiples `k X` give the same point, and their contributions add up (`expectedOrder`). -/
def isogenyMultiplicity (X : MatInt) : ℕ := F.c X.det.natAbs (g⁻¹.1 * reduce p X)

open Classical in
/-- The sum of the multiplicities of `X, 2 X, …, m₀ X` on the sheet `g` if `X` is an isogeny from
`P` to `τ` (all these matrices send `P` to `τ`), and `0` otherwise. Further multiples have the
multiplicity zero. For cyclic `X` it is the order at `τ` that the function with the Hecke divisor of
`P` is to have. -/
noncomputable def expectedOrder (X : MatInt) (P τ : ℍ) : ℕ :=
  if IsIsogeny X P τ then ∑ k ∈ Icc 1 F.m₀, F.isogenyMultiplicity g (k • X) else 0

/-- The sum over `g ∈ SL₂(𝔽_p)` of the multiplicities `isogenyMultiplicity g Z` of an integer matrix
`Z`. Let `f` be the function on `X(p)`, a family of functions `f g` on `ℍ`, that vanishes at the
points isogenous to `P`. Its norm `∏ f g` is invariant under `SL₂(ℤ)` and a polynomial in `j`, and
this number is the exponent of its factor `j - j(Z P)` (`expectedNorm`). -/
def normExponent (Z : MatInt) : ℕ := ∑ g, F.isogenyMultiplicity g Z

/-- The matrices `Z = !![a, b; 0, d]` with `0 ≤ b < d` and degree `1 ≤ a d ≤ m₀`, as pairs `x` with
`x.1 = det Z` and `x.2 = Z`. They represent the cosets `SL₂(ℤ) X` whose multiplicity need not
vanish. -/
abbrev heckeMatrices : Finset (Σ _ : ℕ, MatInt) := (Icc 1 F.m₀).sigma heckeReps

/-- The degree in `j` of the expected norm: the total multiplicity of the Hecke divisor. -/
def normDegree : ℕ := ∑ x ∈ F.heckeMatrices, F.normExponent x.2

/-- The expected norm: the polynomial in `j` with the zeros `j(Z P)`, for the Hecke matrices `Z`, to
the orders `normExponent Z`. Each factor `j - j(Z P)` is multiplied by the value at `P` of the unit
`(Δ ∣ Z) / Δ`, which makes its coefficients small. -/
noncomputable def expectedNorm (P : ℍ) : QSeriesFunction p :=
  ∏ x ∈ F.heckeMatrices, modularPolynomialFactor p x.2 P ^ F.normExponent x.2

variable {P τ : ℍ} {X : MatInt} {f : regularFunctions p}

/-- The multiplicity of `!![a, b; 0, d]` on the sheet `g` is the exponent (`graphMultiplicity`) with
which the formal solution vanishes on the graph `τ = (a P + b) / d`. -/
theorem isogenyMultiplicity_triangular (a d : ℕ) (b : ℤ) :
    F.isogenyMultiplicity g !![a, b; 0, d] = F.graphMultiplicity g a d b := by
  rw [isogenyMultiplicity, eta_fin_two (reduce p _)]
  simp [graphMultiplicity, Int.natAbs_mul]

/-- The multiplicity is invariant under `SL₂(ℤ)`, acting on the sheet and on the matrix. -/
theorem isogenyMultiplicity_coe_mul (γ : SL(2, ℤ)) (X : MatInt) :
    F.isogenyMultiplicity (γ * g) (γ * X) = F.isogenyMultiplicity g X := by
  have cancel : (γ * g : SL(2, ZMod p))⁻¹.1 * reduce p γ = g⁻¹.1 :=
    congrArg Subtype.val (show (γ * g : SL(2, ZMod p))⁻¹ * γ = g⁻¹ by group)
  simp only [isogenyMultiplicity, map_mul, ← mul_assoc, cancel, det_mul, γ.det_coe, one_mul]

/-- The exponent depends only on the coset `SL₂(ℤ) X`, as `SL₂(ℤ)` permutes the sheets. -/
theorem normExponent_coe_mul (γ : SL(2, ℤ)) (X : MatInt) :
    F.normExponent (γ * X) = F.normExponent X :=
  (Fintype.sum_equiv (.mulLeft (γ : SL(2, ZMod p))) _ _ fun g =>
    (F.isogenyMultiplicity_coe_mul g γ X).symm).symm

/-! ### The zeros -/

/-- **A function that vanishes at the Hecke points.** For every `P` there is a nonzero regular
function `f` on `Y(p)` such that each sheet `f g` vanishes at each `τ` at least to the order
`expectedOrder g X P τ`, the sum of the multiplicities of `X, 2 X, …, m₀ X` for any isogeny `X`
from `P` to `τ`. Its pole in `exp (2 π i τ / p)` has order at most `cuspOrder g`, the number of
these zeros that tend to `∞` with `P`. -/
theorem exists_expectedOrder_le_orderAt (P : ℍ) : ∃ f ∈ riemannRochSpace p (F.cuspOrder ·), f ≠ 0 ∧
    ∀ g X τ, F.expectedOrder g X P τ ≤ orderAt (f g) τ := by
  -- Specialise the formal solution at `P`, treat triangular matrices, and then use `SL(2, ℤ)`.
  obtain ⟨S, S_ne, dvd, mem⟩ := F.exists_series_binomialProduct_dvd
  have := NeZero.mk F.m₀.factorial_ne_zero
  obtain ⟨f, hf, ne_zero, le_order⟩ :=
    exists_le_orderAt_of_formal_solution F.m₀.factorial P S_ne mem
  -- For `Z = !![a, b; 0, d]` the multiple `k Z` has the multiplicity `e k` of the graph with the
  -- indices `(a k, d k, k b)`, and all these graphs pass through `Z P = (a P + b) / d`.
  have triangular (g) {m Z} (hZ : Z ∈ heckeReps m) :
      ∑ k ∈ Icc 1 F.m₀, F.isogenyMultiplicity g (k • Z) ≤ orderAt (f g) (moebiusAct Z P) := by
    obtain ⟨a, b, d, ha, hb, -, rfl⟩ := mem_heckeReps.1 hZ
    let β : ZMod p := (b : ℤ)
    let e (k : ℕ) := F.graphMultiplicity g (a * k) (d * k) (k • β)
    have e_eq (k : ℕ) : F.isogenyMultiplicity g (k • !![(a : ℤ), b; 0, d]) = e k := by
      simpa [e, β, mul_comm] using F.isogenyMultiplicity_triangular g (a * k) (d * k) (k * b)
    simp only [e_eq]
    obtain small | large := le_or_gt d F.m₀
    · -- The equation of the graph of `Z` divides those of the `k Z`, and `d` divides the level
      -- `m₀!` of the specialisation.
      have divides : (.C .X ^ d - .C (.C (stdAddChar β)) * .X ^ a) ^ ∑ k ∈ Icc 1 F.m₀, e k ∣ S g :=
        (PowerSeries.pow_dvd_binomialProduct
          (F.graphMultiplicity_eq_zero g) stdAddChar ha hb.pos _ _).trans (dvd g)
      exact le_order g a d _ b ha (Nat.dvd_factorial hb.pos small) divides
    · -- All the degrees `a k d k ≥ d` exceed `m₀`, so the multiplicities vanish.
      have zero (k) (hk : k ∈ Icc 1 F.m₀) : e k = 0 := by
        refine F.graphMultiplicity_eq_zero g _ _ _ ?_
        grw [← (mem_Icc.1 hk).1, ← Nat.succ_le_of_lt ha]
        simpa
      simp [sum_eq_zero zero]
  -- An isogeny is `X = γ Z` with `γ ∈ SL(2, ℤ)` and `Z` triangular. Write the sheet as `γ g`.
  refine ⟨f, hf, ne_zero, fun g' X τ => ?_⟩
  obtain none | isogeny := em' (IsIsogeny X P τ)
  · simp [expectedOrder, none]
  obtain ⟨m, Z, hZ : Z ∈ heckeReps m, γ, rfl, rfl⟩ := isogeny.exists_mem_heckeReps
  obtain ⟨g, rfl⟩ : ∃ g : SL(2, ZMod p), γ * g = g' := mul_left_surjective _ g'
  calc (F.expectedOrder (γ * g) (γ * Z) P (γ • moebiusAct Z P) : ℕ∞)
      = ∑ k ∈ Icc 1 F.m₀, F.isogenyMultiplicity g (k • Z) := by
        rw [expectedOrder, ite_eq_left isogeny]
        simp only [← Matrix.mul_smul, isogenyMultiplicity_coe_mul, Nat.cast_sum]
    _ ≤ orderAt (f g) (moebiusAct Z P) := mod_cast triangular g hZ
    _ = orderAt (f (γ * g)) (γ • moebiusAct Z P) := by
        simp only [← orderAt_comp_smul (f _), apply_smul f]

/-- **Double counting.** The orders at the cusps (`cuspOrder`) add up to `p` times the total
multiplicity of the Hecke matrices (`normDegree`). -/
theorem sum_cuspOrder : ∑ g, F.cuspOrder g = F.normDegree * p := by
  -- Summed over `g`, the multiplicity of `(a, d, b)` has period `d` in `b`. So `d` times its sum
  -- over `b` modulo `p` is `p` times its sum over `0 ≤ b < d`.
  let μ (a d : ℕ) (b : ZMod p) := ∑ g, F.graphMultiplicity g a d b
  have μ_eq (a d b : ℕ) : μ a d b = F.normExponent !![a, b; 0, d] := by
    simp [μ, normExponent, isogenyMultiplicity_triangular]
  have periodic (a d : ℕ) : Function.Periodic (fun b : ℕ => μ a d b) d := fun b =>
    calc μ a d (b + d : ℕ) = F.normExponent !![a, (b + d : ℕ); 0, d] := μ_eq ..
      _ = F.normExponent (ModularGroup.T * !![(a : ℤ), b; 0, d]) := by simp [ModularGroup.coe_T]
      _ = μ a d b := by rw [normExponent_coe_mul, μ_eq]
  calc _ = ∑ x ∈ F.m₀.underHyperbola, x.2 • ∑ b, μ x.1 x.2 b := by
        simp only [cuspOrder, μ, smul_eq_mul, mul_sum, sum_comm (γ := SL(2, ZMod p))]
    _ = ∑ x ∈ F.m₀.underHyperbola, p • ∑ b ∈ range x.2, μ x.1 x.2 b := by
        simp only [(periodic _ _).nsmul_sum_range_zmod]
    _ = _ := by
        simp only [μ_eq, smul_eq_mul, ← mul_sum, Nat.sum_underHyperbola, normDegree,
          sum_sigma, sum_heckeReps, mul_comm]

/-- The expansion of the expected norm in `exp (2 π i τ / p)` has a pole of order at least
`normDegree * p`, as each factor `j - j(Z P)` has a pole of order `p`. -/
theorem orderTop_expectedNorm_le (P : ℍ) :
    (F.expectedNorm P).series.orderTop ≤ (-(F.normDegree * p) : ℤ) := by
  -- Multiply the leading terms of the factors. Their coefficients are values of units.
  have factor (Z) : StartsWith (modularPolynomialFactor p Z P).series (-p) (deltaQuotient Z P) := by
    simpa [modularPolynomialFactor, -map_sub] using
      (startsWith_jFunction_sub p _).smul (deltaQuotient Z P)
  have start : StartsWith (F.expectedNorm P).series (-(F.normDegree * p))
      (∏ x ∈ F.heckeMatrices, deltaQuotient x.2 P ^ F.normExponent x.2) := by
    simpa [expectedNorm, normDegree, sum_mul] using StartsWith.prod fun _ _ => (factor _).pow _
  exact HahnSeries.orderTop_le_of_coeff_ne_zero <| start.coeff_eq.trans_ne <|
    prod_ne_zero_iff.2 fun x hx => pow_ne_zero _ (deltaQuotient_ne_zero (mem_sigma.1 hx).2 P)

open Classical in
/-- Let `P` have no complex multiplication, and let all isogenies from `P` to `τ` be integer
multiples of `X`. The product `expectedNorm` of powers of the `j - j(Z P)`, over the Hecke matrices
`Z` of the input `F`, vanishes at `τ` to an order at most the sum over `g ∈ SL₂(𝔽_p)` of the
multiplicities that `F` gives the multiples of `X` at `g` (`expectedOrder`). -/
theorem orderAt_expectedNorm_le (hP : NonCM P) (generator : GeneratesIsogenies X P τ) :
    orderAt (F.expectedNorm P) τ ≤ ∑ g, (F.expectedOrder g X P τ : ℕ∞) := by
  -- The factor of `Z` is a nonzero constant times `j - j(Z P)`. Its zeros are simple, as `Z P` has
  -- no CM.
  have holo := QSeriesFunction.mdifferentiable (N := p)
  have factor (x) (hx : x ∈ F.heckeMatrices) : orderAt (modularPolynomialFactor p x.2 P) τ =
      if jInvariant (moebiusAct x.2 P) = jInvariant τ then 1 else 0 := by
    rw [modularPolynomialFactor, Algebra.smul_def, map_mul, orderAt_mul_of_ne_zero (holo _) (holo _)
      (by simpa using deltaQuotient_ne_zero (mem_sigma.1 hx).2 P)]
    simpa using!
      (hP.of_isIsogeny (isIsogeny_moebiusAct (mem_sigma.1 hx).2 P)).orderAt_jInvariant_sub τ
  -- So the order of the product is the sum of the exponents of the factors that vanish.
  have order_eq : orderAt (F.expectedNorm P) τ = (∑ x ∈ F.heckeMatrices
      with jInvariant (moebiusAct x.2 P) = jInvariant τ, F.normExponent x.2 : ℕ) := by
    simp +contextual only [expectedNorm, QSeriesFunction.orderAt_prod, map_pow,
      orderAt_pow (holo _), factor]
    simp [sum_filter]
  rw [order_eq]
  norm_cast
  -- These factors belong to distinct multiples of `X`, and there are none unless `X` is an isogeny.
  calc _ ≤ if IsIsogeny X P τ then ∑ k ∈ Icc 1 F.m₀, F.normExponent (k • X) else 0 :=
        generator.sum_heckeReps_le_sum_multiples _ F.normExponent_coe_mul
    _ = ∑ g, F.expectedOrder g X P τ := by
        simp only [normExponent, expectedOrder, sum_ite_irrel, sum_const_zero, sum_comm (γ := ℕ)]

/-- **The norm has only the prescribed zeros.** Let `P` have no complex multiplication. Let `f ≠ 0`
vanish at the points isogenous to `P` at least to the prescribed orders (`expectedOrder`), and let
its pole at each cusp have order at most the number of these points that tend to the cusp
(`cuspOrder`). Then its norm `∏ f g` is a nonzero constant times the polynomial in `j` with the
prescribed zeros (`expectedNorm`). -/
theorem exists_prod_eq_smul_expectedNorm (hP : NonCM P)
    (hf : f ∈ riemannRochSpace p (F.cuspOrder ·)) (ne : f ≠ 0)
    (le_order : ∀ g X τ, F.expectedOrder g X P τ ≤ orderAt (f g) τ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∏ g, f g = c • F.expectedNorm P := by
  -- Both norms are invariant, and the first vanishes at least to the order of the expected norm
  -- `R`, also at `∞`.
  set R := F.expectedNorm P
  have order_le (τ) : orderAt R τ ≤ orderAt (∏ g, f g :) τ := by
    obtain ⟨X, generator⟩ := hP.exists_generatesIsogenies τ
    grw [F.orderAt_expectedNorm_le hP generator, le_order, QSeriesFunction.orderAt_prod]
  have pole_le : (-(F.normDegree * p) : ℤ) ≤ (∏ g, f g).series.orderTop := by
    rw [map_prod]
    exact le_orderTop_prod (fun g _ => hf g) (by simp [← Nat.cast_sum, F.sum_cuspOrder])
  have R_smul (γ : SL(2, ℤ)) (τ) : R (γ • τ) = R τ := by
    simp [R, expectedNorm, modularPolynomialFactor, jInvariant_smul, -ModularGroup.sl_moeb]
  obtain ⟨c, norm_eq⟩ : ∃ c : ℂ, ∏ g, f g = c • R :=
    exists_eq_smul_of_orderAt_le (prod_apply_smul (regularFunctions.mem_forms f)) R_smul
      (F.orderTop_expectedNorm_le P) pole_le order_le
  refine ⟨c, fun zero => ?_, norm_eq⟩
  simp [zero, Finset.prod_eq_zero_iff, apply_ne_zero f ne] at norm_eq

/-! ### The normalised function -/

variable (P f) in
/-- A function with the Hecke divisor of `P`: a function on `X(p)`, regular on `Y(p)` and given by
the family `f g`, with poles of order at most `N` in `exp (2 π i τ)`, which vanishes at the images
of `P` under integer matrices, with the multiplicities that the Borcherds input `F` prescribes
(`expectedOrder`), and whose norm `∏ f g` is the polynomial in `j` with these zeros
(`expectedNorm`). So without CM it has no other zeros (`HasHeckeDivisor.orderAt_le`). It imitates a
Borcherds product in two variables with the first fixed at `P`; the analogue in level one is the
modular polynomial `Φ_m(j(P), j)`. -/
structure HasHeckeDivisor : Prop where
  /-- Each expansion has a pole of order at most `N p` in `exp (2 π i τ / p)`, that is, at most `N`
  in `exp (2 π i τ)`. -/
  mem : f ∈ riemannRochSpace p fun _ => F.poleOrderBound * p
  /-- Each sheet vanishes at least to the expected order, for every `X`. -/
  le_orderAt (g : SL(2, ZMod p)) (X : MatInt) (τ : ℍ) : F.expectedOrder g X P τ ≤ orderAt (f g) τ
  /-- The norm is the expected norm. This fixes the constant factor in `f` up to a root of unity. -/
  prod_eq : ∏ g, f g = F.expectedNorm P

/-- **A unit that balances the poles.** Some regular function `u` on `Y(p)` has a nonzero constant
norm `∏ u g = c`, so is a unit, and has a pole of order at most `2 p - p α` in `exp (2 π i τ / p)`
at each cusp `g`. Here `α = triangularExcess (g ψ)`, which is `1` or `p`, is the factor in the bound
`cuspOrder g ≤ N p α / 2` of `Abel.Pole`; for `ψ = 1` it is `p` at the upper triangular `g`.
Multiplication by `u ^ e` turns poles of order at most `e p α` into poles of order at most
`2 e p`. It is used with `e = N / 2`. -/
theorem _root_.Serre.exists_prod_eq_algebraMap_and_poleLE (hψ : ψ ≠ 0) :
    ∃ u ∈ riemannRochSpace p fun g => 2 * p - p * triangularExcess (g.1 * ψ),
      ∃ c ≠ 0, ∏ g, u g = algebraMap ℂ _ c := by
  -- Take the family of the translates `lineUnit (g v)` of `Δ(p τ) / Δ(τ)`.
  obtain ⟨v, hv, excess_eq⟩ := exists_triangularExcess_eq_one hψ
  let u : regularFunctions p :=
    ⟨fun g => lineUnit (g.1 *ᵥ v), (lineUnit_mem_arithmeticForms v).mem_regularFunctions⟩
  have u_ne (τ) : (∏ g, u g) τ ≠ 0 := by
    simpa [u, Finset.prod_eq_zero_iff] using
      fun g : SL(2, ZMod p) => lineUnit_ne_zero (mulVec_ne_zero hv g) τ
  obtain ⟨c, norm_u⟩ : ∃ c, ∏ g, u g = algebraMap ℂ _ c :=
    exists_eq_algebraMap_of_ne_zero (prod_apply_smul (regularFunctions.mem_forms u)) u_ne
  refine ⟨u, fun g => ?_, c, by simpa [norm_u] using u_ne I, norm_u⟩
  -- The leading exponent of `u g` is at least `p α - 2 p`.
  have start := startsWith_lineUnit (mulVec_ne_zero hv g)
  split_ifs at start with lower
  · -- The unit has a zero of order `p ^ 2 - p`, and `α ≤ p`.
    refine start.le_orderTop ?_
    grw [neg_sub, triangularExcess, ite_le_sup, sup_of_le_right NeZero.one_le]
    linarith [p.cast_nonneg (α := ℤ)]
  · -- The unit has a pole of order `p - 1`, and `α = 1`.
    obtain ⟨b, start⟩ := start
    exact start.le_orderTop (by grind [excess_eq _ lower])

/-- **Few isogenies of large degree.** The norm `∏ f g` has the factors `j - j(Z P)`, for the Hecke
matrices `Z`, with the exponents `normExponent Z`. So counted, the degrees `det Z` add up to at most
`p ^ 10 N |SL₂(𝔽_p)|`, where `N = F.poleOrderBound`. This crude bound enters the size of the
norm (`norm_map_prod_le`). -/
theorem sum_mul_normExponent_le : ∑ x ∈ F.heckeMatrices, x.1 * F.normExponent x.2 ≤
    p ^ 10 * (Fintype.card SL(2, ZMod p) * F.poleOrderBound) := by
  -- There are at most `m ^ 2` matrices of degree `m`, and the weights fall like `m ^ (-5)`.
  let C : ℝ := p ^ 10 * (Fintype.card SL(2, ZMod p) * (F.poleOrderBound / 25))
  have exponent_le {m Z} (hZ : Z ∈ heckeReps m) : F.normExponent Z ≤ C / m ^ 5 := by
    push_cast [normExponent, isogenyMultiplicity, det_of_mem_heckeReps hZ, Int.natAbs_natCast]
    grw [F.c_le_poleOrderBound_div_mul, isogenyWeight_le F.one_le F.le_p (pos_of_mem_heckeReps hZ),
      sum_const, card_univ]
    exact le_of_eq (by ring)
  rify
  calc _ ≤ ∑ m ∈ Icc 1 F.m₀, C * (1 / m ^ 2) := by
        rw [sum_sigma]
        gcongr with m hm
        grw [sum_le_sum fun Z hZ => mul_le_mul_of_nonneg_left (exponent_le hZ) m.cast_nonneg,
          sum_const, nsmul_eq_mul, card_heckeReps_le]
        exact le_of_eq (by push_cast; field)
    _ ≤ C * (4 ^ 2 / 6) := by
        grw [← mul_sum, sum_le_hasSum _ (fun _ _ => by positivity) hasSum_zeta_two, Real.pi_le_four]
    _ ≤ C * 25 := by
        gcongr
        norm_num
    _ = _ := by ring

/-- **Abel's theorem for the Hecke points.** The main theorem of the folder `Abel`: the divisor that
a Borcherds input prescribes is that of a function. If `P` has no complex multiplication, there is a
function on `X(p)` with the Hecke divisor of `P`, poles of order at most `N` and the prescribed norm
(`HasHeckeDivisor`). -/
theorem exists_hasHeckeDivisor (hP : NonCM P) : ∃ f, F.HasHeckeDivisor P f := by
  -- The norm of `f` is some constant `c` times the expected norm. Multiply `f` by the power
  -- `e = N / 2` of a unit `u` that balances the poles, and by a constant `κ` that mends the norm.
  obtain ⟨f, hf, ne, le_order⟩ := F.exists_expectedOrder_le_orderAt P
  obtain ⟨c, hc, norm_f⟩ := F.exists_prod_eq_smul_expectedNorm hP hf ne le_order
  obtain ⟨u, hu, c', hc', norm_u⟩ := exists_prod_eq_algebraMap_and_poleLE F.ne_zero
  let e := 5 * 10 ^ 5 * F.L
  obtain ⟨κ, hκ⟩ : ∃ κ, κ ^ Fintype.card SL(2, ZMod p) = (c * c' ^ e)⁻¹ :=
    IsAlgClosed.exists_pow_nat_eq _ Fintype.card_pos
  refine ⟨κ • (u ^ e * f), Submodule.smul_mem _ κ fun g => ?pole, fun g X τ => ?zeros, ?norm⟩
  case pole =>
    refine le_orderTop_mul (le_orderTop_pow (hu g) e le_rfl) (hf g) ?_
    have le := F.cuspOrder_le g
    unfold poleOrderBound at le ⊢
    push_cast [e]
    linarith
  case zeros =>
    grw [le_order, ← smul_mul_assoc, MulMemClass.coe_mul, Pi.mul_apply, map_mul,
      orderAt_mul (QSeriesFunction.mdifferentiable _) (f g).mdifferentiable]
    exact le_add_self
  case norm =>
    calc _ = (κ ^ Fintype.card SL(2, ZMod p) * (c * c' ^ e)) • F.expectedNorm P := by
          simp [prod_smul, prod_mul_distrib, prod_pow, norm_u, norm_f, ← map_pow,
            ← Algebra.smul_def, smul_smul]
      _ = _ := by rw [hκ, inv_mul_cancel₀ (by simp [hc, hc']), one_smul]

/-! ### Bounds for the order at a point -/

/-- On the sheet `1` the expected order for an isogeny `X` of degree `d` is the sum of the
multiplicities `c (k ^ 2 d) (k X mod p)`. -/
theorem expectedOrder_one (hX : IsIsogeny X P τ) : F.expectedOrder 1 X P τ =
    ∑ k ∈ Icc 1 F.m₀, F.c (k ^ 2 * X.det.natAbs) (k • reduce p X) := by
  simp [expectedOrder, hX, isogenyMultiplicity, ↓det_smul_of_tower, Int.natAbs_mul, Int.natAbs_pow]

namespace HasHeckeDivisor

variable {F} (hf : F.HasHeckeDivisor P f)
include hf

/-- The norm has degree at most `N |SL₂(𝔽_p)|` in `j`, as each of its factors `f g` has a pole of
order at most `N`. -/
theorem normDegree_le : F.normDegree ≤ Fintype.card SL(2, ZMod p) * F.poleOrderBound := by
  -- Compare the two bounds for the pole of the norm.
  have pole : (-(Fintype.card SL(2, ZMod p) * F.poleOrderBound * p) : ℤ) ≤
      (F.expectedNorm P).series.orderTop := by
    rw [← hf.prod_eq, map_prod]
    exact le_orderTop_prod (fun g _ => hf.mem g) (by simp [mul_assoc])
  have le : (F.normDegree * p : ℤ) ≤ Fintype.card SL(2, ZMod p) * F.poleOrderBound * p :=
    le_of_neg_le_neg (WithTop.coe_le_coe.1 (pole.trans (F.orderTop_expectedNorm_le P)))
  exact Nat.le_of_mul_le_mul_right (mod_cast le) (NeZero.pos p)

/-- **There are no other zeros.** Let `f` have the Hecke divisor of a point `P` without complex
multiplication, and let all isogenies from `P` to `τ` be multiples of `X`. Then the order of `f 1`
at `τ` is at most the expected one. -/
theorem orderAt_le (hP : NonCM P) (generator : GeneratesIsogenies X P τ) :
    orderAt (f 1) τ ≤ F.expectedOrder 1 X P τ := by
  -- The lower bounds fill the order of the norm, so there is no room in the factor `g = 1`.
  rw [← ENat.add_le_add_iff_right (k := ∑ g ∈ univ.erase 1, F.expectedOrder g X P τ) (by simp)]
  calc _ ≤ ∑ g, orderAt (f g) τ := by grw [← add_sum_erase _ _ (mem_univ 1), hf.le_orderAt]
    _ = orderAt (F.expectedNorm P) τ := by rw [← hf.prod_eq, QSeriesFunction.orderAt_prod]
    _ ≤ _ := (F.orderAt_expectedNorm_le hP generator).trans_eq (add_sum_erase _ _ (mem_univ 1)).symm

/-- **Lower bound for the order.** The multiplicities of the Borcherds input are at least
`L = N / 10 ^ 6` on the hyperplane `tr (X adj ψ) = 0` up to the degree `T`. Let `X` be an isogeny
from `P` to `τ` whose reduction lies in this hyperplane, and let `k ^ 2 det X ≤ T`. Then `f 1`
vanishes at `τ` to order at least `L k`, as each of `X, 2 X, …, k X` has degree at most `T`. -/
theorem mul_le_orderAt (hX : IsIsogeny X P τ) (orthogonal : detPairing ψ (reduce p X) = 0) {k : ℕ}
    (det_le : k ^ 2 * X.det ≤ T) : (F.L * k : ℕ) ≤ orderAt (f 1) τ := by
  grw [← hf.le_orderAt 1 X τ, Nat.cast_le, F.expectedOrder_one hX]
  have d_pos := hX.1
  lift X.det to ℕ using d_pos.le with d
  norm_cast at d_pos det_le
  have le_c (i) (hi : i ≤ k) : F.L ≤ F.c (i ^ 2 * d) (i • reduce p X) :=
    F.le_c (by grw [hi, det_le]) (by rw [map_nsmul, orthogonal, smul_zero])
  -- The multiplicity of `k X` is not zero, so its degree is at most `m₀`.
  have k_le : k ≤ F.m₀ :=
    calc k ≤ k ^ 2 * d := le_mul_of_le_of_one_le (Nat.le_self_pow two_ne_zero k) d_pos
      _ ≤ F.m₀ := le_of_not_gt fun lt => (F.L_pos.trans_le (le_c k le_rfl)).ne' (F.eq_zero lt _)
  -- So the sum has `k` terms that are at least `L`.
  grw [← k_le]
  simpa [mul_comm k] using card_nsmul_le_sum (Icc 1 k) _ _ fun i hi => le_c i (mem_Icc.1 hi).2

/-- **Upper bound for the order.** Let `f` have the Hecke divisor of a point `P` without complex
multiplication, let all isogenies from `P` to `τ` be multiples of `X`, and let `W ≥ 1`. If `X` is
itself an isogeny, of degree `d`, suppose that `T / d ≤ W ^ 2` if `X mod p` is orthogonal to `ψ`,
and `T ^ 3 / d ≤ W ^ 2` if it is a multiple of `ψ`. Then the order of `f 1` at `τ` is at most `N W`.
Here `ψ^⊥` and `𝔽_p ψ` carry the multiplicities of the Borcherds input and `T` is its range of
degrees; the two conditions make the weights of all `k X` add up to at most `W`. -/
theorem orderAt_le_mul (hP : NonCM P) (generator : GeneratesIsogenies X P τ) {W : ℕ} (hW : 1 ≤ W)
    (orthogonal : IsIsogeny X P τ → detPairing ψ (reduce p X) = 0 → T ≤ W ^ 2 * X.det.natAbs)
    (parallel : IsIsogeny X P τ → reduce p X ∈ ZMod p ∙ ψ → T ^ 3 ≤ W ^ 2 * X.det.natAbs) :
    orderAt (f 1) τ ≤ (F.poleOrderBound * W : ℕ) := by
  grw [hf.orderAt_le hP generator, Nat.cast_le]
  obtain none | hX := em' (IsIsogeny X P τ)
  · simp [expectedOrder, none]
  -- The multiplicities are at most `N / 50` times the weights, which add up to at most `W`.
  rw [F.expectedOrder_one hX]
  rify
  grw [F.c_le_poleOrderBound_div_mul, ← mul_sum, sum_isogenyWeight_multiples_le F.one_le F.le_p hW
    (Int.natAbs_pos.2 hX.1.ne') (orthogonal hX) (parallel hX),
    div_le_self (by positivity) (by norm_num)]

end HasHeckeDivisor

end Serre.BorcherdsInput
