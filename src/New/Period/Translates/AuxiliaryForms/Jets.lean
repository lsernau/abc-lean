import New.Period.Translates.AuxiliaryForms.Interpolation
import New.Period.Translates.AuxiliaryForms.DiagonalJets
import New.Period.Translates.AuxiliaryForms.Rotation
import New.Period.JetConditions.Defs

/-!
# The jet theorem: heights of derivatives along the diagonal

The entries of the determinant in the period bound are derivatives of forms on a power of a
hermitian symmetric domain `𝒳`, restricted to the diagonal, as for Hilbert modular forms on `ℍ ^ d`.
This file bounds their heights almost linearly in their order. The power is the domain of an
extension `E` to a totally real field `E.F`, with one *copy* of `𝒳` for each embedding. Heights are
measured against the coordinates `Θ`, of weight `k`, of one quotient of `𝒳`
(`HasDominatedCoordinates`).

Main result (`HasDominatedCoordinates.hasDominatedJets`, used in `AuxiliaryForms.Main`): for a small
extension, some differential operators that detect zeros of order `m` take forms of bounded level,
of a weight at most `m` and divisible by `k`, and with values of bounded height on the Hecke orbit
of the CM base point `x₀` to forms that are integral over `ℤ[Θ]` and at most `2 ^ (m Q)` times a
power of `|Θ|`; think of `Q` as a power of a bound for `log m`, the logarithm of the level and the
sizes of the data. So the conditions for vanishing to order `m` lie in the span of the values of
such forms. For two copies the operators imitate `((∂₁ + ∂₂) ^ i ∂₁ ^ j f)(x, x)`, `i, j ≤ m`,
which span all derivatives of order at most `m`, as `∂₂ = (∂₁ + ∂₂) - ∂₁`. Idea: induct on the
copies. Interpolate (`Interpolation`), differentiate on `𝒳`, that is, along all copies at once, and
remove the derivatives along the copies not yet reached (`Rotation`).
-/

open Matrix Pointwise Size Module
open scoped Classical

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {τ : GrowthScale} {t κ m : ℕ}
  {J : T.baseModel.Atlas T.weight} {ι : Type}

local notation "Θ" => holomorphicComponent D (Model.θ (CongruenceTower.baseModel T))

/-- The weight of the coordinates `Θ_i`. -/
local notation "k" => CongruenceTower.weight T

/-- The coordinates in which to differentiate: those of the chart `J`, times a constant. -/
local notation "a" => Model.WronskianChart.frame J

/-!
### Terms

* The *degree* of a form is its weight over `k`. `Θ` *dominates* `f` in degree `d` at the cost `e`
  if `f` is integral over `ℤ[Θ]` and `|f| ≤ 2 ^ e |Θ| ^ d` (`IntegrallyDominates`).
* Let `a_0, …, a_N`, `N = dim 𝒳`, be the coordinates of a chart `J`, with Wronskian `W`. The *nodes*
  are the points `β x₀` at which the boundary form `a_0` is not zero. The *covariant derivative*
  `W ^ k ∂ / ∂ a_p` regards a function as homogeneous of some degree in the `a_p`. This degree is a
  free parameter; forms go to forms if it is their own degree. A *word* is a list of indices `p`,
  and stands for the composite of these derivatives.
* The *diagonal jet* (`diagonalJet`, in `DiagonalJets`) for a list of copies applies a word along
  the last copy, then a word along the diagonal of the last two, and so on, and restricts to the
  diagonal of all copies.
* `HasSmallDenominator e`: numbers of *logarithmic height* at most `e`, that is, with a common
  denominator and numerators with conjugates at most `2 ^ e`.
  `HasSmallHeckeValues w F m X`: forms of weight
  `w ≤ m ≤ 2 ^ X` and level at most `2 ^ X` whose values at the `β x₀`, for `β` of one denominator
  at most `2 ^ Y`, have height at most `m (X + Y)`, for all `Y`. `HasHeightLE J j X e φ`: forms of
  degree `j` and level at most `2 ^ X` whose quotients by `Θ (J 0) ^ j`, times one common
  denominator with conjugates at most `2 ^ e`, are dominated by `Θ / Θ (J 0)` at the cost `e`.
* The `τ t` are terms of a growth scale (`GrowthScale`): `τ t ^ τ.dim t ≤ τ (t + 1)`, where
  `τ.dim t` bounds the rank. So `τ (t + 200)` stands for a power of `τ t`, with an exponent that
  does not grow with levels or orders.
-/

variable (J) in
/-- The value at the base point `x₀` of the iterated covariant derivative along the list `l` of `m`
indices, as a linear form on holomorphic functions. The function is given the degree `d`. The
coordinates are the translates `a ∣ β`: the slash action of the real automorphism `β`, in the weight
`k` of `Θ`, on the coordinates `a = J.frame` of the chart `J`. On a translate `F ∣ β` of a form of
degree `d` this is the value of a derivative of `F` at `β x₀`, up to a power of the factor of
automorphy. -/
def IsRealAut.iteratedDerivValue {β} (aut : D.IsRealAut β) (d : ℕ)
    (l : List.Vector (Fin (D.dim + 1)) m) : Dual ℂ D.holomorphic :=
  (evalAtPoint D.basePoint).toLinearMap ∘ₗ
    Derivation.covariantDerivWord k D.fixedChart.derivation (aut.slashHom k ∘ a) d l.1

/-- A word has order at most its length `m`: each letter lowers the order of a zero by at most
one. -/
theorem IsRealAut.iteratedDerivValue_eq_zero {β} (aut : D.IsRealAut β) {d} {l : List.Vector _ m} {F}
    (hF : F ∈ D.vanishingIdeal D.basePoint (m + 1)) : aut.iteratedDerivValue J d l F = 0 :=
  Ideal.pow_le_self one_ne_zero (Derivation.covariantDerivWord_mem_pow (by rwa [l.2, add_comm]))

namespace CongruenceTower.HasDominatedCoordinates

variable (h : T.HasDominatedCoordinates τ t) {d e j : ℕ}
  {φ : ι → D.holomorphic} (hφ : T.HasHeightLE J j (τ t) e φ)
  {β} (hβ : β ∈ D.autDenLE (2 ^ τ t))
  (ne : (D.holomorphicComponent T.baseModel.θ (J 0)).1 (hβ.1.onDomain D.basePoint) ≠ 0)
  (l : ι → List.Vector (Fin (D.dim + 1)) m) (size_le : j + m ≤ 2 ^ τ t) (lt : j + m < e)
include h

/-- **Forms of small height have dominated multiples.** Let the `φ i` have degree `j`, level at most
`2 ^ X` and height at most `e`, where `e ≥ (j + 1) X + j`. Let the boundary form `Θ (J 0)`
be nonzero at `y`. Then one multiplier `u` with `u y ≠ 0` takes the `φ i` to forms of
degree `e` that are integral over `ℤ[Θ]` and at most `2 ^ e |Θ| ^ e` (`IsDominatedForm`). -/
theorem exists_isDominatedForm {X} (hφ : T.HasHeightLE J j X e φ) {y} (ne : (Θ (J 0)).1 y ≠ 0)
    (le : (j + 1) * X + j ≤ e) :
    ∃ u : D.holomorphic, u.1 y ≠ 0 ∧ ∀ i, T.IsDominatedForm e e (u * φ i) := by
  -- Write `e = r + j`, and multiply by `Θ (J 0) ^ r` and by a common denominator `q`.
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, e = r + j := ⟨e - j, by omega⟩
  obtain ⟨q, q_ne, -, dominates⟩ :=
    integrallyDominatesUpToDenominator_pow_mul hφ.ne_zero hφ.dominates (le_of_add_le_left le)
  -- The products are forms of one level.
  obtain ⟨M, hM, forms⟩ := hφ.hasLogLevelLE
  have product (i) : q • (Θ (J 0) ^ r * φ i) ∈ D.formSpace (D.congruenceSubgroup (T.M * M)) _ :=
    Submodule.smul_mem _ q <| (h.isChartOfLevel_mul J M).pow_mul_mem
      (formSpace_anti (congruenceSubgroup_anti (dvd_mul_left ..)) (forms i)) r
  refine ⟨q • Θ (J 0) ^ r, by simp [ne, q_ne], fun i => ?_⟩
  rw [smul_mul_assoc]
  exact ⟨monomial_mem_smoothPolys (mul_pos T.M.pos hM.1) (product i), dominates i⟩

include hφ ne size_le lt

/-- **Derivatives of forms of small height have small values.** Let the forms `φ i` have degree `j`
and height at most `e`, and let `j + m` be less than `e`. Let `β x₀` be a node, and let `2 ^ τ t`
bound the level of the `φ i`, `j + m` and the denominator of `β`. Apply words of length `m` to the
`φ i ∣ β`, in the coordinates `a ∣ β` and in the true degree `j`. The values at `x₀` have a common
denominator and numerators with conjugates at most `2 ^ (e τ (t + 115))`. -/
theorem hasSmallDenominator_covariantDerivWord :
    HasSmallDenominator (e * τ (t + 115)) fun i =>
      hβ.1.iteratedDerivValue J j (l i) (hβ.1.slashHom (k * j) (φ i)) := by
  -- Take the ring of a level of the forms.
  have ℓ_le := h.dim_add_one_mul_weight_le
  set ℓ := (D.dim + 1) * k
  obtain ⟨M, hM, forms⟩ := hφ.hasLogLevelLE
  have mem (i) := formSpace_anti (D.congruenceSubgroup_anti (dvd_mul_left M T.M)) (forms i)
  have A := h.isChartOfLevel_mul J M
  obtain ⟨w, smallRing⟩ := h.exists_isSmallAffineRing le_rfl (X := τ (t + 2)) (g := τ (t + 105))
    ⟨mul_pos T.M.pos hM.1, by small [h.level_le, hM.2]⟩ (by small) A
  have size : (j + 1) * τ t + j + D.dim + m * (τ t + 2 * ℓ + 2) ≤ 2 ^ τ (t + 105) := by
    grw [ℓ_le]
    small [le_of_add_le_left size_le, le_of_add_le_right size_le, h.dim_domain_le]
  -- By Bernstein's inequality the derivatives have a small height, so small values at the node.
  let r := (j + 1) * τ t + m * (τ t + ℓ + 2)
  let φ' (i) := Derivation.covariantDerivWord k D.fixedChart.derivation a j (l i).1 (φ i)
  have height : IntegrallyDominatesUpToDenominator (e + m * (3 * τ (t + 105) + 5)) r _
      fun i => RiemannDomain.toMeromorphic (φ' i) /
        RiemannDomain.toMeromorphic (Θ (J 0)) ^ (j + m * ℓ) :=
    A.integrallyDominatesUpToDenominator_covariantDerivWord smallRing mem hφ.dominates
      (fun i => (l i).2) size
  have values := hβ.1.hasSmallDenominator_slashHom hφ.ne_zero height
    (mt hβ.1.slashHom_apply_eq_zero_iff.1 ne) (h.hasSmallDenominator hβ)
  -- Words commute with `β`, so these are the numbers to be bounded.
  have value (i) : hβ.1.iteratedDerivValue J j (l i) (hβ.1.slashHom (k * j) (φ i)) =
      evalAtPoint D.basePoint (hβ.1.slashHom (k * (j + m * ℓ)) (φ' i)) := by
    simp only [← (l i).2, ℓ, φ', slashHom_covariantDerivWord hβ.1 h.pos]
    rfl
  rw [funext value]
  refine values.mono ?_
  unfold r
  calc _ ≤ e * (3 * τ (t + 105) + 6 + (4 * τ t + 3 * ℓ + 5) * τ (t + 15)) := by
        grw [show j + 1 ≤ e by omega, show j ≤ e by omega, show m ≤ e by omega]
        lia
    _ ≤ _ := Nat.mul_le_mul_left e (by small)

/-- **Raising the degree.** A covariant derivative extends a function to the cone over the domain as
a homogeneous function, so it depends on a degree `d`: for `F = a₀ ^ d f (a₁ / a₀)`, the derivative
`∂F / ∂a₀` has the term `d F / a₀`. A derivative along only some of the copies needs a degree below
the true degree `j`. This theorem treats higher degrees, and the next interpolates from them.

Let the `φ i` have degree `j` and height at most `e`, let `j + m` be less than `e`, and let
`2 ^ τ t` bound their level, `j + m` and the denominator of `β`. Let `β x₀` be a node. Apply words
of length `m` to the `φ i ∣ β`, in the coordinates `a ∣ β` and with the degree `j + y`,
`0 < y ≤ 2 m + 1`, in place of `j`. The values at `x₀` have a common denominator and numerators
with conjugates at most `2 ^ (e τ (t + 1110))`. Indeed the derivatives of the products with forms of
degree `y` have small values, and rotations about `x₀` remove the derivatives that fall on these
forms (`hasSmallDenominator_apply_one`). -/
theorem hasSmallDenominator_degree_add {y} (hy : y ∈ Set.Ioc 0 (2 * m + 1)) :
    HasSmallDenominator (e * τ (t + 1110)) fun i =>
      hβ.1.iteratedDerivValue J (j + y) (l i) (hβ.1.slashHom (k * j) (φ i)) := by
  -- Take a power of a coordinate `Θ_b` that is not zero at `x₀`. Its degree and its bound `M` are
  -- below multiples of `e`, and so are all costs.
  obtain ⟨I, b_ne : (Θ (I 0)).1 D.basePoint ≠ 0⟩ :=
    h.exists_atlas_apply_ne_zero D.basePoint
  set b := I 0
  have m_le : m ≤ 2 ^ τ t := le_of_add_le_right size_le
  have y_le : y ≤ 2 ^ τ (t + 5) := hy.2.trans (by small)
  set M := y * τ t with hM
  have power : D.HasSmallHeckeValues (k * y) (fun _ : Unit => Θ b ^ y) M (τ (t + 10)) :=
    (h.hasSmallHeckeValues.mono (by small)).of_mem_pow hy.1 ⟨hM.ge, hM ▸ by small⟩
      fun _ => Set.pow_mem_pow ⟨b, rfl⟩
  have M_le : M ≤ e * (2 * τ t) := by grw [hM, ← mul_assoc, show y ≤ e * 2 by grind]
  set E := e * τ (t + 1010) with hE
  have cost : e + M * τ (t + 1005) ≤ E := by
    grw [M_le, mul_assoc, ← mul_one_add, show 1 + 2 * τ t * τ (t + 1005) ≤ τ (t + 1010) by small]
  have room : j + m + M < E := by
    grw [← cost, ← τ.one_le (t + 1005)]
    omega
  -- Insert one more factor. This gives functionals `Λ i` of order `m`.
  let Λ (i) := hβ.1.iteratedDerivValue J (j + y) (l i) ∘ₗ .mulLeft ℂ (hβ.1.slashHom (k * j) (φ i))
  have order (i F) (hF : F ∈ D.vanishingIdeal D.basePoint (m + 1)) : Λ i F = 0 :=
    hβ.1.iteratedDerivValue_eq_zero (Ideal.mul_mem_left _ _ hF)
  -- They are small on the translates `Θ_b ^ y ∣ g`, as these are `G ∣ β` for forms `G` with small
  -- Hecke values.
  have translates (g) (hg : g ∈ D.autDenLE (2 ^ τ (t + 114))) :
      HasSmallDenominator (E * τ (t + 335)) fun i => Λ i (hg.1.slashHom (k * y) (Θ b ^ y)) := by
    obtain ⟨G, hG, eq : ∀ i : ι, hβ.1.slashHom _ (G i) = hg.1.slashHom _ (Θ b ^ y)⟩ :=
      ((power.slashHom hg).comp fun _ => ()).exists_slashHom_eq hβ
    replace hG : D.HasSmallHeckeValues (k * y) G M (τ (t + 195)) := hG.mono (by small)
    -- Heights add in the products `φ G`, which have the true degree `j + y`.
    have product : T.HasHeightLE J (j + y) (τ (t + 220)) E (φ * G) :=
      (hφ.mul ((h.mono le_self_add).hasHeightLE_of_hasSmallHeckeValues hG)).mono (by small) cost
    have degree_lt : j + y + m < E := by
      grw [← room, hM, ← τ.one_le t]
      omega
    simpa [Λ, mul_add k j y, IsRealAut.slashHom_mul, eq] using
      (h.mono le_self_add).hasSmallDenominator_covariantDerivWord product
        (autDenLE_mono (by small) hβ) ne l ((add_right_comm ..).trans_le (by small)) degree_lt
  -- Rotations about `x₀` remove the new factor, whose value at `x₀` is small and not zero.
  have order_lt : m + k * y < E * τ (t + 335) :=
    lt_mul_of_lt_of_one_le (by grind [power.weight_mem.2]) (τ.one_le _)
  have base : HasSmallDenominator (E * τ (t + 335)) fun _ => evalAtPoint D.basePoint (Θ b ^ y) :=
    power.hasSmallDenominator.mono (Nat.mul_le_mul (by omega) (by small))
  have values : HasSmallDenominator (E * τ (t + 340)) (Λ · 1) := .of_mul_mul <|
    h.hasSmallDenominator_apply_one h.dimAbsorbs order_lt m_le order
      (by simp [b_ne]) base translates
  simpa [Λ] using values.of_mul_mul

/-- **Any degree.** Let the `φ i` have degree `j` and height at most `e`. Let `j + m` be less than
`e`, and let `2 ^ τ t` bound their level, `j + m` and the denominator of `β`. Let `β x₀` be a node.
Apply words of length `m` to the `φ i ∣ β`, with any degree `d ≤ 2 ^ τ t` in place of the true
degree `j`. The values at `x₀` have logarithmic height at most `e τ (t + 1120)`, as they are
polynomials in `d` whose values at `j + 1, …, j + 2 m + 1` are small. -/
theorem hasSmallDenominator_of_degree_le (le : d ≤ 2 ^ τ t) :
    HasSmallDenominator (e * τ (t + 1120)) fun i =>
      hβ.1.iteratedDerivValue J d (l i) (hβ.1.slashHom (k * j) (φ i)) := by
  -- The values in the degree `p` are those of polynomials `P i` of degree `m` at `p`.
  have polynomial (i) : ∃ P : MvPolynomial Unit ℂ, P.totalDegree ≤ m ∧
      ∀ p : ℕ, P.eval p = hβ.1.iteratedDerivValue J p (l i) (hβ.1.slashHom (k * j) (φ i)) := by
    simpa only [zero_add, (l i).2] using!
      Derivation.covariantDerivWord_polynomial_in_degree (evalAtPoint D.basePoint) 0 (l i).1 _
  choose P P_le P_eq using polynomial
  -- They are small in the degrees `j + y`, which form a grid of small numbers on the line.
  have small {p : ℕ} (le : p ≤ 2 ^ τ (t + 21)) : HasSmallDenominator (τ (t + 21)) (p : Unit → ℂ) :=
    .of_integrallyDominates fun _ => .natCast le
  have grid (y : Set.Ioc 0 (2 * m + 1)) : HasSmallDenominator (τ (t + 21)) ↑(j + y.1) :=
    have y_le : y.1 ≤ 2 ^ τ (t + 5) := y.prop.2.trans (by small [le_of_add_le_right size_le])
    small (by small [le_of_add_le_left size_le])
  have values (y : Set.Ioc 0 (2 * m + 1)) :
      HasSmallDenominator (e * τ (t + 1110)) fun i => (P i).eval ↑(j + y.1) := by
    simpa only [P_eq] using h.hasSmallDenominator_degree_add hφ hβ ne l size_le lt y.2
  -- A nonzero polynomial of degree at most `2 m` does not vanish at all these `2 m + 1` numbers.
  have detects (Q : MvPolynomial Unit ℂ) (le : Q.totalDegree ≤ 2 * m)
      (zero : ∀ y : Set.Ioc 0 (2 * m + 1), Q.eval ↑(j + y.1) = 0) : Q = 0 := by
    by_contra ne
    obtain ⟨n, n_le, value_ne⟩ :=
      Q.exists_eval_add_natCast_ne_zero ne le Nat.cast_injective.injOn (j + 1)
    exact value_ne (by simpa [add_assoc] using! zero ⟨1 + n (), by grind⟩)
  -- Interpolate to the degree `d`.
  have line : Fintype.card Unit ≤ τ.dim (t + 21) := τ.le_dim_of_le_add_two (by simp)
  have order_lt : m < e * τ (t + 1110) := lt_mul_of_lt_of_one_le (by omega) (τ.one_le _)
  have interpolated :
      HasSmallDenominator (e * τ (t + 1110) * τ (t + 41)) fun i => (P i).eval d :=
    MvPolynomial.hasSmallDenominator_eval line P_le order_lt
      (by small [le_of_add_le_right size_le]) grid detects values (small (by small))
  simpa only [P_eq] using interpolated.of_mul_mul

end CongruenceTower.HasDominatedCoordinates

namespace WeilRestriction

variable (E : D.WeilRestriction)

/-- The extension of a rational automorphism has no larger denominator. -/
theorem extendHom_mem_autDenLE {B : ℕ} {β} (hβ : β ∈ D.autDenLE B) :
    E.extendHom ℚ β ∈ E.datum.autDenLE B :=
  have ⟨_, le, hecke⟩ := hβ.2
  (E.isHecke_extendHom hecke).mem_autDenLE le

namespace ProductChart

variable {E} (C : E.ProductChart) {L : List (E.F →+* ℂ)} {F : ι → E.datum.holomorphic}

variable (h : T.HasDominatedCoordinates τ t)
include h

variable (hL : L.length ≤ finrank ℚ E.F) (hE : finrank ℚ E.F ≤ τ.dim t)
include hL hE

/-- Let `τ t` bound the coordinates `Θ`, and so their weight `k` (`HasDominatedCoordinates`). If
`0 < k κ ≤ m` and `L.length ≤ [E.F : ℚ] ≤ τ.dim t`, the degree of the jets plus the number of
letters in `L.length + 2` words is less than `m τ (t + 7)`. -/
theorem degreeAfterDeriv_add_lt (weight : k * κ ∈ Set.Ioc 0 m) :
    E.degreeAfterDeriv .univ k κ (L.length * m) + (L.length + 2) * m < m * τ (t + 7) := by
  grw [degreeAfterDeriv, Nat.le_mul_of_pos_left κ h.pos, weight.2, Finset.card_univ,
    NumberField.Embeddings.card, mul_right_comm, ← add_mul, ← add_mul, mul_comm]
  exact Nat.mul_lt_mul_of_pos_left (by small [hL.trans hE, h.dim_add_one_mul_weight_le])
    (weight.1.trans_le weight.2)

variable (orbit : E.datum.HasSmallHeckeValues (T.weight * κ) F m (τ t))
  (u : ι → Stream' (List.Vector (Fin (D.dim + 1)) m))
include orbit

/-- **Values bound heights.** Let `r = L.length ≤ [E.F : ℚ] ≤ τ.dim t`, which bounds the degree of
the jets for the list `L` of copies (`diagonalJet`). Call forms on the power of the domain *bounded
by* `X` if their level is at most `2 ^ X` and their values on the Hecke orbit of `x₀` have small
height (`HasSmallHeckeValues`, for `m` and `X`). For each point `β x₀` off the zeros of `Θ (J 0)`,
with `β` of denominator at most `2 ^ τ (t + 760)`, let the jets in the coordinates `a ∣ β` of all
forms bounded by `τ (t + 760)` have values at `x₀` of logarithmic height at most
`m τ (t + 760 + 2000 r)`. Then the jets in the coordinates `a` of forms bounded by `τ t` have height
at most `m A`, for `A ≥ τ (t + 2000 r + 820)`. -/
theorem hasHeightLE_diagonalJet_of_values {A} (large : τ (t + 2000 * L.length + 820) ≤ A)
    (values : ∀ β (hβ : β ∈ D.autDenLE (2 ^ τ (t + 760))),
      (Θ (J 0)).1 (hβ.1.onDomain D.basePoint) ≠ 0 →
      ∀ G, E.datum.HasSmallHeckeValues (k * κ) G m (τ (t + 760)) →
      HasSmallDenominator (m * τ (t + 760 + 2000 * L.length)) fun p : ι × T.baseModel.Γ =>
        evalAtPoint D.basePoint (C.diagonalJet k (hβ.1.slashHom k ∘ a) κ (u p.1) L (G p))) :
    T.HasHeightLE J (E.degreeAfterDeriv .univ k κ (L.length * m)) (τ (t + 30)) (m * A)
      fun i => C.diagonalJet k a κ (u i) L (F i) := by
  let j := E.degreeAfterDeriv .univ k κ (L.length * m)
  have j_lt : j < m * τ (t + 7) :=
    le_self_add.trans_lt (degreeAfterDeriv_add_lt h hL hE orbit.weight_mem)
  -- The coordinates and the `F i` are forms of level `T.M M`, hence so are the jets.
  obtain ⟨M, hM, forms⟩ := orbit.hasLogLevelLE
  have level : D.HasLogLevelLE (k * j) (τ (t + 10)) fun i => C.diagonalJet k a κ (u i) L (F i) :=
    ⟨T.M * M, ⟨mul_pos T.M.pos hM.1, by small [h.level_le, hM.2]⟩, fun i =>
      C.diagonalJet_mem_formSpace h.pos (h.isChartOfLevel_mul J M).frame_mem_formSpace
        (formSpace_anti (congruenceSubgroup_anti (dvd_mul_left ..)) (forms i))⟩
  -- By interpolation it is enough to bound the values of their translates at the nodes.
  let e := m * τ (t + 760 + 2000 * L.length)
  have cost : e * τ (t + 810) ≤ m * A :=
    (mul_assoc ..).trans_le (Nat.mul_le_mul_left m (large.trans' (by small)))
  have lt_e : j < e := j_lt.trans_le (Nat.mul_le_mul_left m (by small))
  have j_le : j ≤ 2 ^ τ (t + 10) := j_lt.le.trans (by small [orbit.le_two_pow])
  refine ((h.mono le_self_add).hasHeightLE_of_values lt_e level (fun β hβ ne => ?_) j_le).mono
    le_rfl cost
  -- The translate of a jet of `F i` by `γ` in the group of the model and by `β` is the jet of
  -- `F' = F i ∣ γ ∣ β` in the coordinates `a ∣ β`.
  have moved := E.extendHom_mem_autDenLE hβ
  let F' (p : ι × T.baseModel.Γ) :=
    moved.1.slashHom (k * κ) ((isRealAut_coe (E.extendAut p.2)).slashHom (k * κ) (F p.1))
  have translates : E.datum.HasSmallHeckeValues (k * κ) F' m (τ (t + 760)) :=
    (((orbit.comp Prod.fst).slashHom_coe _).slashHom moved).mono (by small)
  have frame (l) : a l ∈ D.formSpace _ k := Submodule.smul_mem _ _ (h.mem_formSpace _)
  simpa only [j, C.slashHom_coe_diagonalJet h.pos frame (Subtype.prop _),
    C.slashHom_diagonalJet h.pos _ moved.1 (map_tensorOne Rat.cast_zero)] using
    values β (autDenLE_mono (by small) hβ) ne F' translates

/-- **Diagonal jets have values of height linear in their order.** Let
`L.length ≤ [E.F : ℚ] ≤ τ.dim t`, the bound for dimensions and exponents that goes with the growth
scale `τ`, and let `τ t` bound the CM base point of the power (`HasSmallSpecialBasePoint`). Take
forms `F i` of weight `k κ ≤ m` and level at most `2 ^ τ t` on the power of the domain whose values
on the Hecke orbit of `x₀` have small height (`HasSmallHeckeValues`). Let `β` have denominator at
most `2 ^ τ t`, and let `Θ (J 0)` be nonzero at `β x₀`. The diagonal jets for `L` and words of
length `m`, in the coordinates `a ∣ β`, have values at `x₀` of logarithmic height at most
`m τ (t + 2000 L.length)`: each copy costs `2000` steps of the scale. For two copies the jets
imitate `((∂₁ + ∂₂) ^ m ∂₁ ^ m F)(x, x)`. -/
theorem hasSmallDenominator_diagonalJet (base : E.datum.HasSmallSpecialBasePoint τ t)
    {β} (hβ : β ∈ D.autDenLE (2 ^ τ t)) (ne : (Θ (J 0)).1 (hβ.1.onDomain D.basePoint) ≠ 0) :
    HasSmallDenominator (m * τ (t + 2000 * L.length)) fun i =>
      evalAtPoint D.basePoint (C.diagonalJet k (hβ.1.slashHom k ∘ a) κ (u i) L (F i)) := by
  induction L generalizing t ι β with
  | nil =>
    -- The jets are the restrictions to the diagonal, with the values of the forms.
    have value (G) : (E.restrictDiagonal G).1 D.basePoint = G.1 E.datum.basePoint :=
      congrArg G.1 (Subtype.ext E.base_eq_diagonal_mulVec.symm)
    simpa [diagonalJet, jetOperator, value] using orbit.hasSmallDenominator
  | cons i₀ L ih => ?_
  -- Let `Λ` be the derivative of the jet for `L` along the first word, on the whole diagonal. The
  -- jet for `i₀ :: L` is what remains of `Λ` without the derivatives along the copies outside this
  -- list.
  replace hL : L.length ≤ finrank ℚ E.F := L.length.le_succ.trans hL
  let a' := hβ.1.slashHom k ∘ a
  -- The word is applied in the degree `d` of the listed copies, below the full degree `j`.
  let d := E.degreeAfterDeriv (i₀ :: L).toFinset k κ (L.length * m)
  let j := E.degreeAfterDeriv .univ k κ (L.length * m)
  have d_le : d ≤ j := Nat.add_le_add_right (Nat.mul_le_mul_right κ (Finset.card_le_univ _)) _
  let Λ (i) := hβ.1.iteratedDerivValue J d (u i).head ∘ₗ C.diagonalJet k a' κ (u i).tail L
  -- Degrees and orders are below `m τ (t + 7)`, so below the height `e` and `2 ^ τ (t + 10)`.
  have lt : j + (L.length + 2) * m < m * τ (t + 7) :=
    degreeAfterDeriv_add_lt h hL hE orbit.weight_mem
  let e := m * τ (t + 2000 * L.length + 1015)
  have le_e : m * τ (t + 7) ≤ e := Nat.mul_le_mul_left m (by small)
  have size_le : m * τ (t + 7) ≤ 2 ^ τ (t + 10) := by small [orbit.le_two_pow]
  -- The `Λ i` are small on the translates `F i ∣ g`.
  have derivatives (g) (hg : g ∈ E.datum.autDenLE (2 ^ τ (t + 124))) :
      HasSmallDenominator (e * τ (t + 1345)) fun i => Λ i (hg.1.slashHom (k * κ) (F i)) := by
    -- Write `F ∣ g = H ∣ β`. By induction jets for `L` have small values, so the jets `φ i` of `H`
    -- have a small height.
    have moved := E.extendHom_mem_autDenLE hβ
    obtain ⟨H, hH, eq⟩ := (orbit.slashHom hg).exists_slashHom_eq moved
    let φ (i) := C.diagonalJet k a κ (u i).tail L (H i)
    have values (β) (hβ : β ∈ D.autDenLE (2 ^ τ (t + 955))) (ne) (G)
        (hG : E.datum.HasSmallHeckeValues (k * κ) G m (τ (t + 955))) :
        HasSmallDenominator (m * τ (t + 955 + 2000 * L.length)) fun p : ι × T.baseModel.Γ =>
          evalAtPoint D.basePoint
            (C.diagonalJet k (hβ.1.slashHom k ∘ a) κ (u p.1).tail L (G p)) :=
      ih (h.mono le_self_add) hL (by small) hG _ (base.mono le_self_add) hβ ne
    have height : T.HasHeightLE J j (τ (t + 225)) e φ :=
      C.hasHeightLE_diagonalJet_of_values (h.mono (t.le_add_right 195)) hL (by small)
        (hH.mono (by small)) _ (τ.mono (by omega)) values
    -- Differentiate in the lower degree `d`.
    have size_le' : j + m ≤ 2 ^ τ (t + 225) := by small [show j + m ≤ 2 ^ τ (t + 10) by lia]
    have lowered : HasSmallDenominator (e * τ (t + 1345)) fun i =>
        hβ.1.iteratedDerivValue J d (u i).head (hβ.1.slashHom (k * j) (φ i)) :=
      (h.mono le_self_add).hasSmallDenominator_of_degree_le height (autDenLE_mono (by small) hβ)
        ne _ size_le' (show j + m < e by lia) (d_le.trans (le_of_add_le_left size_le'))
    have commute (i) : hβ.1.slashHom (k * j) (φ i) =
        C.diagonalJet k a' κ (u i).tail L (hg.1.slashHom (k * κ) (F i)) := by
      rw [C.slashHom_diagonalJet h.pos _ moved.1 (map_tensorOne Rat.cast_zero), eq]
    simpa only [commute] using! lowered
  -- The `Λ i` have order `(L.length + 1) m`. Rotations put the variables of the other copies to
  -- zero in the Taylor polynomials of this order. This leaves the jets for `i₀ :: L`.
  have order (i G) (hG : G ∈ E.datum.vanishingIdeal E.datum.basePoint ((L.length + 1) * m + 1)) :
      Λ i G = 0 :=
    hβ.1.iteratedDerivValue_eq_zero (C.diagonalJet_mem (by lia) hG)
  have order_lt : (L.length + 1) * m + k * κ < e * τ (t + 1345) :=
    lt_mul_of_lt_of_one_le (by grind [orbit.weight_mem.2]) (τ.one_le _)
  have order_le : (L.length + 1) * m ≤ 2 ^ τ (t + 10) := by lia
  let z := (C.block (i₀ :: L).toFinset).indicator C.coordinate
  obtain ⟨P, taylor, projected :
      HasSmallDenominator (e * τ (t + 1345) * τ (t + 210)) fun i => Λ i ((P i).aeval z)⟩ :=
    (base.mono (t.le_add_right 10)).exists_taylor_hasSmallDenominator h.dimAbsorbs
      (C.exists_mul_basis_eq (i₀ :: L).toFinset) order_lt order_le order derivatives
  -- The jets are the `Λ i` of the polynomials `P i` without the variables of the other copies.
  have value (i) : evalAtPoint D.basePoint (C.diagonalJet k a' κ (u i) (i₀ :: L) (F i)) =
      Λ i ((P i).aeval z) := by
    rw [C.diagonalJet_apply_basePoint (L := i₀ :: L) (taylor i),
      C.diagonalJet_cons (C.aeval_mem_functionsOfCopies _ _)]
    rfl
  have cost : e * τ (t + 1345) * τ (t + 210) ≤ m * τ (t + 2000 * L.length + 2000) := by
    rw [mul_assoc, mul_assoc]
    exact Nat.mul_le_mul_left m (by small)
  rw [funext value, List.length_cons, mul_add_one, ← add_assoc]
  exact projected.mono cost

end ProductChart

end WeilRestriction

/-- **The jet theorem: differential operators that detect zeros and keep heights almost linear in
their order.** The domain `𝒳'` of `𝔤 ⊗ E.F` is a power of the domain `𝒳` of `𝔤`. Let `Θ` be the
projective coordinates of the tower `T`. Let the term `τ t` of a growth scale bound their heights
(`h`) and the CM base point of `𝒳'` (`base`), let `τ.dim t` bound the degree of `E.F`, and let
`Q ≥ τ (t + 2000 [E.F : ℚ] + 820)`. Let forms `Ψ i` on `𝒳'` have a weight `w` that is a multiple of
that of `Θ`. The hypothesis `orbit` (`HasSmallHeckeValues`) asks that `0 < w ≤ m ≤ 2 ^ τ t`, that
the level is at most `2 ^ τ t`, and that the values at the Hecke points of one denominator up to
`2 ^ Y` have logarithmic height at most `m (τ t + Y)`.

For `y ∈ 𝒳` the jets of order below `m` of `Ψ` at `(y, …, y)` lie in the span of values at `y` of
vectors of forms on `𝒳` of degree `m Q`, integral over `ℤ[Θ]` and at most `2 ^ (m Q) |Θ| ^ (m Q)`.
Their jets of order below `i` at any `x` are jets of order below `i + m Q` of `Ψ` at `(x, …, x)`
(`HasDominatedJets`). -/
theorem CongruenceTower.HasDominatedCoordinates.hasDominatedJets (h : T.HasDominatedCoordinates τ t)
    {E : D.WeilRestriction} (hE : finrank ℚ E.F ≤ τ.dim t)
    (base : E.datum.HasSmallSpecialBasePoint τ t) {w Q : ℕ}
    (le_Q : τ (t + 2000 * finrank ℚ E.F + 820) ≤ Q) (dvd : k ∣ w) [Fintype ι] {Ψ : ι → _}
    (orbit : E.datum.HasSmallHeckeValues w Ψ m (τ t)) (y : D.domain) :
    T.HasDominatedJets
      (fun x i ↦ (E.datum.vanishingIdeal (E.isMorphism_diagonal.onDomain x) i).jets ℂ Ψ)
      y m (m * Q) := by
  -- In a product chart take one operator for each choice of words of length `m`, in the coordinates
  -- of a chart `J` whose boundary form is not zero at `y`. Its values have a degree `j`.
  -- Multiply by a form `u` of degree `m Q - j` that is not zero at `y`.
  have hw := orbit.weight_mem
  obtain ⟨κ, rfl⟩ := dvd
  obtain ⟨J, ne⟩ := h.exists_atlas_apply_ne_zero y
  obtain ⟨C⟩ := E.nonempty_productChart
  let copies := (Finset.univ : Finset (E.F →+* ℂ)).toList
  have few : copies.length ≤ finrank ℚ E.F := by simp [copies, NumberField.Embeddings.card]
  -- The jets have small values on the Hecke orbit, hence a small height.
  let j := E.degreeAfterDeriv .univ k κ (copies.length * m)
  let jet (u : Stream' (List.Vector _ m)) := C.diagonalJet k J.frame κ u copies
  have height : T.HasHeightLE J j (τ (t + 30)) (m * Q) fun p : _ × _ => jet p.1 (Ψ p.2) :=
    C.hasHeightLE_diagonalJet_of_values h few hE (orbit.comp Prod.snd) Prod.fst
      (le_Q.trans' (τ.mono (by omega))) fun β hβ ne G hG => C.hasSmallDenominator_diagonalJet
        (h.mono le_self_add) few (by small) hG _ (base.mono le_self_add) hβ ne
  -- Their degree `j` is linear in `m`, so their products with one multiplier `u` are dominated.
  have j_lt : j < m * τ (t + 7) :=
    le_self_add.trans_lt (WeilRestriction.ProductChart.degreeAfterDeriv_add_lt h few hE hw)
  have degree_le : (j + 1) * τ (t + 30) + j ≤ m * Q := by
    grw [Nat.add_one_le_of_lt j_lt, j_lt, mul_assoc, ← mul_add, ← le_Q]
    exact Nat.mul_le_mul_left m (by small)
  obtain ⟨u, u_ne, dominated⟩ := h.exists_isDominatedForm height ne degree_le
  -- The multiples `P v` of the jets lower the order at `(x, …, x)` by at most `m Q`.
  let P (v) := LinearMap.mulLeft ℂ u ∘ₗ jet v
  have loss : copies.length * m ≤ j :=
    le_add_left (Nat.le_mul_of_pos_right _ (by positivity [h.pos]))
  have lowers (x i i') (le : i + m * Q ≤ i') (v f)
      (hf : f ∈ E.datum.vanishingIdeal (E.isMorphism_diagonal.onDomain x) i') :
      P v f ∈ D.vanishingIdeal x i :=
    Ideal.mul_mem_left _ _ <| C.diagonalJet_mem (by omega) hf
  -- Their values at `y` detect the order `m` at `(y, …, y)`, as the chart is étale at `y`.
  have detects (f) (zero : ∀ v, evalAtPoint y (P v f) = 0) :
      f ∈ E.datum.vanishingIdeal (E.isMorphism_diagonal.onDomain y) m :=
    Ideal.pow_le_pow_right m.le_succ <| C.mem_vanishingIdeal_of_diagonalJet_eq_zero h.pos
      (right_ne_zero_of_mul hw.1.ne') (h.wronskian_apply_ne_zero J ne)
      fun v => by simpa [P, u_ne] using zero v
  exact (Ideal.jets_le_span (φ := fun v ↦ (evalAtPoint y).toLinearMap ∘ₗ P v) detects).trans <|
    Submodule.span_mono <| Set.range_subset_iff.2 fun v ↦ ⟨P v ∘ Ψ, fun i ↦ dominated (v, i),
      fun x i i' le ↦ Ideal.jets_comp_le (lowers x i i' le v), rfl⟩

end HermitianDatum



