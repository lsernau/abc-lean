import New.Corollaries.Serre.Abel.HeckeRelation
import Lib.Modular.Forms.Family
import Lib.Modular.Forms.Hecke
import Lib.PowerSeries.PolarProduct

/-!
# The formal solution of Abel's problem near the cusps

This file solves a weak form of Abel's problem in formal power series: it finds a function that
vanishes at least on a prescribed divisor. `Abel.Zeros` specialises the solution to the auxiliary
function for Serre uniformity. The divisor consists of the points isogenous to a variable point `P`
near `∞`, with the multiplicities of a Borcherds input `F` (`BorcherdsInput`) of prime level `p`. A
function on `Y(p)` is a family of functions on `ℍ`, its *sheets*, indexed by `g ∈ SL₂(𝔽_p)`; the
*cusp* `g` is `∞` on the sheet `g`. Put `x = exp (2 π i P / p)`, `y = exp (2 π i τ / p)` and
`ζ = exp (2 π i / p)`. The point `τ = (a P + b) / d` lies on the curve `y ^ d = ζ ^ b x ^ a`. Let
`Π(g)` be the product of these equations with their multiplicities on the sheet `g`, and `ν(g)`
(`cuspOrder`) its degree in `y`.

Main result (`exists_series_binomialProduct_dvd`): there are power series `S g` in `x` and `y`, not
all zero and divisible by `Π(g)`, such that each coefficient in `x` of the family `S g / y ^ ν(g)`
is a function on `Y(p)`. The model is `j(P) - j(τ) = x⁻¹ exp (-∑ η_M x ^ M / M)` in level one, where
the `η_M` are the Hecke transforms of `j(τ) - 744`. Take instead those of the modular function of
`F`. Then `-∑ η_M x ^ M / M` has the same poles in `y` as `log (Π(g) / y ^ ν(g))`, so its
exponential is a multiple of `Π(g) / y ^ ν(g)`.
-/

open Matrix Modular PowerSeries Finset
open ZMod (stdAddChar)
open scoped MatrixGroups LaurentSeries

namespace Serre.BorcherdsInput

variable {p T : ℕ} [Fact p.Prime] {ψ : MatMod p} (F : BorcherdsInput T ψ) (g : SL(2, ZMod p))

/-- The multiplicity `c` in degree `a d` at `g⁻¹ !![a, b; 0, d]`. It is the multiplicity, on the
sheet `g`, of the graph `τ = (a P + b) / d`, so the exponent of its equation `y ^ d - ζ ^ b x ^ a`
in `x = exp (2 π i P / p)`, `y = exp (2 π i τ / p)`, with `ζ = exp (2 π i / p)`. The matrix is
multiplied by `g⁻¹` because the sheet `g` at `X P` is the sheet `1` at `γ⁻¹ X P`, for `γ ∈ SL₂(ℤ)`
above `g`. -/
def graphMultiplicity (a d : ℕ) (b : ZMod p) : ℕ := F.c (a * d) (g⁻¹.1 * !![(a : ZMod p), b; 0, d])

/-- The order `ν(g)` at the cusp `g`: the number of Hecke points `(a P + b) / d`, with multiplicity,
that tend to this cusp of `X(p)` as `P → ∞`. It is the degree in `y` of the product of the
`y ^ d - ζ ^ b x ^ a` with the exponents `graphMultiplicity`, and it bounds the pole at `g` of the
function that vanishes at these points (`exists_expectedOrder_le_orderAt`). -/
def cuspOrder : ℕ := ∑ x ∈ F.m₀.underHyperbola, ∑ b, x.2 * F.graphMultiplicity g x.1 x.2 b

/-- The multiplicity vanishes in the degrees `a d > m₀`. -/
theorem graphMultiplicity_eq_zero (a d : ℕ) (b : ZMod p) (large : F.m₀ < a * d) :
    F.graphMultiplicity g a d b = 0 :=
  F.eq_zero large _

/-- **Principal parts from the multiplicities.** Put `y = exp (2 π i τ / p)` and
`ζ = exp (2 π i / p)`, and let `c_g(a, d, b)` be the multiplicity of the point `τ = (a P + b) / d`
on the sheet `g` (`graphMultiplicity`). For each `M` there is a regular function `η` on `Y(p)` whose
coefficient of `y ^ (-l)` at the cusp `g`, for `l ≥ 0`, is `∑ a ζ ^ (b k) c_g(a, l / k, b)`. The sum
is over `b ∈ 𝔽_p` and over `k a = M` with `k ∣ l`.

These sums occur in the logarithm of the product of the equations `1 - ζ ^ b x ^ a / y ^ d`. The
function `η` is the `M`-th Hecke transform of the modular function of the Borcherds input `F`. -/
theorem exists_regular_principalPart_eq_heckeSum (M : ℕ) :
    ∃ η : regularFunctions p, ∀ g (l : ℕ), (η g).series.coeff (-l) =
      ∑ x ∈ M.divisorsAntidiagonal with x.1 ∣ l,
        x.2 * ∑ b, F.graphMultiplicity g x.2 (l / x.1) b * stdAddChar b ^ x.1 := by
  -- Take the `M`-th Hecke transform of the function `f` of the input `F`.
  obtain ⟨f, hf, transform_eq⟩ := F.mem_poleCoeffs
  -- The multiplicities are the Fourier transform, along the second column, of the polar
  -- coefficients of `f`. Fourier inversion in `b` therefore gives `heckeCoeff`.
  have inversion (k a d : ℕ) (g : SL(2, ZMod p)) :
      a * ∑ b, F.graphMultiplicity g a d b * stdAddChar b ^ k = heckeCoeff a k f (-d) g := by
    have multiplicity_eq (b) : F.graphMultiplicity g a d b =
        rowTransform !![(a : ZMod p), b; 0, d] fun Y => (f (Y * g.1)).series.coeff
          (-(a * d : ℕ)) := by
      have det_eq : (g⁻¹.1 * !![(a : ZMod p), b; 0, d]).det = (a * d : ℕ) := by simp [det_adjugate]
      simpa only [rowTransform_inv_mul, Rat.cast_natCast] using! (transform_eq _ _ det_eq).symm
    calc _ = a * ((p : ℂ)⁻¹ * ∑ b, (f (!![(k : ZMod p), b; 0, a] * g.1)).series.coeff
            (-(a * d : ℕ)) * stdAddChar (b * -(d : ZMod p))) := by
          simp only [multiplicity_eq, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
            sum_rowTransform_mul]
      _ = _ := by simp [heckeCoeff, div_eq_mul_inv, mul_assoc, -cons_mul]
  refine ⟨⟨_, (hf.heckeOperator M).mem_regularFunctions⟩, fun g l => ?_⟩
  calc _ = ∑ x ∈ M.divisorsAntidiagonal with x.1 ∣ l, heckeCoeff x.2 x.1 f (-(l / x.1 : ℕ)) g := by
        simp +contextual [coeff_heckeOperator, sum_filter, Int.natCast_dvd_natCast,
          Int.neg_ediv_of_dvd]
    _ = _ := by simp only [inversion]

/-- **A formal function that vanishes on the graphs `τ = (a P + b) / d`.** There are power series
`S g` in `x` over `ℂ⟦y⟧`, for `g ∈ SL₂(𝔽_p)`, not all zero, such that `S g` is a multiple of the
product `Π(g)` of the equations `y ^ d - ζ ^ b x ^ a` with the exponents `graphMultiplicity`, and
for each `k` the coefficients of `x ^ k` in the `S g / y ^ ν(g)` are the expansions at the cusps `g`
of one regular function on `Y(p)`. Here `ν(g)` (`cuspOrder`) is the degree of `Π(g)` in `y`. In the
statement the outer variable of `ℂ⟦X⟧⟦X⟧` is `x` and the inner one is `y`, `binomialProduct` is
`Π(g)`, and `.single (-ν) 1` is `y ^ (-ν)`. -/
theorem exists_series_binomialProduct_dvd : ∃ S : SL(2, ZMod p) → ℂ⟦X⟧⟦X⟧, S ≠ 0 ∧
    (∀ g, binomialProduct stdAddChar (F.graphMultiplicity g) F.m₀ ∣ S g) ∧
    ∀ k, ∃ t : regularFunctions p,
      ∀ g, (t g).series = .single (-F.cuspOrder g : ℤ) 1 * ↑(coeff k (S g)) := by
  -- Take `Θ = exp (-∑ η_M x ^ M / M)` (`ofPowerSums`), over the ring of regular functions on
  -- `Y(p)`.
  choose η poles using F.exists_regular_principalPart_eq_heckeSum
  let : Algebra ℚ (regularFunctions p) := .compHom _ (algebraMap ℚ ℂ)
  let Θ : (regularFunctions p)⟦X⟧ := ofPowerSums η
  let ev (g) := QSeriesFunction.series.comp <|
    (Pi.evalRingHom (fun _ => QSeriesFunction p) g).comp (regularFunctions p).val.toRingHom
  -- At the cusp `g` it is a multiple `S g` of the equation, divided by `y ^ cuspOrder`.
  have multiple (g) : ∃ S, binomialProduct stdAddChar (F.graphMultiplicity g) F.m₀ ∣ S ∧
      ∀ k, ev g (coeff k Θ) = .single (-F.cuspOrder g : ℤ) 1 * ↑(coeff k S) := by
    simp only [← coeff_map (ev g), Θ, map_ofPowerSums]
    exact exists_binomialProduct_dvd_eq_ofPowerSums (F.graphMultiplicity_eq_zero g) stdAddChar
      fun M l _ => poles M g l
  choose S dvd coeff_eq using multiple
  refine ⟨S, fun zero => ?_, dvd, fun k => ⟨coeff k Θ, (coeff_eq · k)⟩⟩
  -- The constant term of `Θ` is `1`.
  simpa [zero, Θ, constantCoeff_ofPowerSums] using coeff_eq 1 0

end Serre.BorcherdsInput
